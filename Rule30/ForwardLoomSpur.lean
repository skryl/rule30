import Rule30.DoubleRelayBobbinTrack

/-! A nine-state detector for literal cyclic-tag commands. It sees
only the phase and head bit. A low head always leaves it unchanged. -/
namespace Rule30.ForwardLoom.Spur
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open CTS (Program Config)
open Code (Position shift)
set_option Elab.async false

inductive Pulse where
  | idle
  | x0
  | x1
  | y
  deriving DecidableEq, Repr

/-- none is the latched state. Otherwise remember the residue
of the count and whether the last high was an X. -/
abbrev Meter := Option (Fin 4 × Bool)

def residue (n : Nat) : Fin 4 := ⟨n%4, Nat.mod_lt _ (by decide)⟩
def fresh : Meter := some (0,false)

def mark (i : Nat) (a : Bool) : Pulse :=
  if !a then .idle else if 2 ≤ i%4 then .y else if i < 4 then .x0 else .x1

def tick (target : Fin 4) (r : Meter) (k : Pulse) : Meter :=
  match k with
  | .idle => r
  | .y => r.map fun z => (z.1,false)
  | .x0 => r.map fun z => (if z.2 then z.1 else z.1+1,true)
  | .x1 => r.bind fun z => if z.2 then some z else
      if z.1=target then none else some (0,true)

variable {p : Program} (t : Fin 4)

def pulse (c : Config p) := mark c.phase.val (c.tape.headD false)

/-- One transition per raw deletion, including padding zeros. -/
def listen (c : Config p) (r : Meter) : Nat → Meter
  | 0 => r
  | n+1 => listen (CTS.next c) (tick t r (pulse c)) n

def fired (c : Config p) := ∃n,listen t c fresh n=none

theorem plus (c : Config p) (r : Meter) (m n : Nat) :
    listen t c r (m+n)=listen t (iterateSource CTS.next c m) (listen t c r m) n := by
  induction m generalizing c r with
  | zero => rw [Nat.zero_add,iterateSource,listen]
  | succ m ih => rw [Nat.succ_add,listen,listen,iterateSource,ih]

theorem last (c : Config p) (r : Meter) (n : Nat) :
    listen t c r (n+1)=tick t (listen t c r n) (pulse (iterateSource CTS.next c n)) :=
  plus t c r n 1

theorem latched (k : Pulse) : tick t none k=none := by cases k <;> rfl

theorem persists (c : Config p) (r : Meter) {i j : Nat} (h : listen t c r i=none)
    (e : i≤j) : listen t c r j=none := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  clear e
  induction k with
  | zero => exact h
  | succ n ih => rw [Nat.add_succ,last,ih,latched]

theorem first (c : Config p) {i : Nat} (h : listen t c fresh (i+1)=none)
    (e : listen t c fresh i≠none) :
    pulse (iterateSource CTS.next c i)=.x1 ∧ listen t c fresh i=some (t,false) := by
  rw [last] at h
  cases z : listen t c fresh i with
  | none => contradiction
  | some v =>
    rcases v with ⟨a,b⟩
    cases b <;> cases g : pulse (iterateSource CTS.next c i) <;>
      simp [tick,z,g] at h ⊢
    exact h

def feed (i : Position p) (r : Meter) : Word → Meter
  | [] => r
  | a::w => feed (shift i 1) (tick t r (mark i.val a)) w

theorem feed_append (i : Position p) (r : Meter) (u v : Word) :
    feed t i r (u++v)=feed t (shift i u.length) (feed t i r u) v := by
  induction u generalizing i r with
  | nil => rw [List.nil_append,List.length_nil,Code.zero,feed]
  | cons a u ih => rw [List.cons_append,feed,feed,ih,Code.wrap]

theorem raw (i : Position p) (r : Meter) (u v : Word) :
    listen t (⟨i,u++v⟩ : Config p) r u.length=feed t i r u := by
  induction u generalizing i v r with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,List.length_cons,listen,feed]
    cases a
    · exact ih (shift i 1) _ _
    change listen t (⟨shift i 1,(u++v)++p.rules i⟩ : Config p)
      (tick t r (mark i.val true)) u.length=_
    rw [List.append_assoc,ih]

theorem sweep (c : Config p) (r : Meter) :
    listen t c r c.tape.length=feed t c.phase r c.tape := by
  simpa using raw t c.phase r c.tape []

end Rule30.ForwardLoom.Spur
