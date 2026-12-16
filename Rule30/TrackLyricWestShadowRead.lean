import Rule30.TrackLyricWestShadow

/-! A run of the actual two-photo observer with an arbitrary live
starting date. It reads only the predetermined one-cell signal. Its
first nonzero pair selects a unique branch at every command. -/
namespace Rule30.TrackLyric.West.Shadow
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Slots (trace pair stopColumn increment)
set_option Elab.async false
set_option maxHeartbeats 1150000
set_option maxRecDepth 1300

def read (p : CTS.Program) (f : Nat → Bool) (q : Nat) (b : Option Bool) :=
  ∃i,i<Slots.span p q ∧ pair p f q i true=TrackPairRead.code b ∧
    ∀j,j<i → pair p f q j true=(false,false)

inductive chain (p : CTS.Program) (f : Nat → Bool) : Nat → Nat → Prop where
  | terminal {q} : read p f q none → chain p f q 0
  | next {q m a} : read p f q (some a) → q<increment p q true a →
      chain p f (increment p q true a) m → chain p f q (m+1)

variable {p : CTS.Program} {f : Nat → Bool} {n k m t r q : Nat}
  {a : Bool} {b d : Option Bool} {u v w : Word}

theorem apart (b : Option Bool) : TrackPairRead.code b≠(false,false) := by
  cases b with
  | none => decide
  | some a => cases a <;> decide

theorem unique (h : read p f q b) (l : read p f q d) : b=d := by
  obtain ⟨i,_,x,y⟩ := h
  obtain ⟨j,_,z,w⟩ := l
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact False.elim (apart b (x.symm.trans (w _ a)))
  · subst j
    have e := x.symm.trans z
    cases b with
    | none =>
      cases d with
      | none => rfl
      | some a => cases a <;> contradiction
    | some a =>
      cases d with
      | none => cases a <;> contradiction
      | some b => cases a <;> cases b <;> first | rfl | contradiction
  exact False.elim (apart d (z.symm.trans (y _ a)))

theorem deterministic (h : chain p f q m) (l : chain p f q r) : m=r := by
  induction h generalizing r with
  | terminal b =>
    cases l with
    | terminal _ => rfl
    | next d _ _ => have := unique b d;contradiction
  | next b _ _ ih =>
    cases l with
    | terminal d => have := unique b d;contradiction
    | next d _ c =>
      obtain rfl := Option.some.inj (unique b d)
      exact congrArg Nat.succ (ih c)

theorem codeAt (p : CTS.Program) (l : w.length≤n) (v : Word) :
    read p (trace p w) (offset w n v) v.head? := stopColumn p (enough l v) true

theorem duration (p : CTS.Program) (l : w.length<n) (z : w≠[]) (a : Bool) (v : Word) :
    increment p (offset w n (a::v)) true a=
      offset w n (a::v)+Queue.cost p (3*n) a v := by
  have h := enough (Nat.le_of_lt l) (a::v)
  rw [increment,Digits.decoded h,(Empty.address (by omega) z h).2,Queue.cost,Queue.limit,
    show 3*n+3+3*v.length=3*(n+(a::v).length) by simp;omega,Nat.pow_mul,Nat.add_assoc]
  rfl

theorem next (p : CTS.Program) (l : w.length<n) (z : w≠[]) (a : Bool) (v : Word) :
    offset w n (a::v)<increment p (offset w n (a::v)) true a ∧
    increment p (offset w n (a::v)) true a=
      offset w (n+1) (v++Queue.production p (3*n) a) := by
  obtain ⟨d,e⟩ := Queue.crossed p (3*n) a v
  have x := enough (Nat.le_of_lt l) (a::v)
  have y := enough (show w.length≤n+1 by omega) (v++Queue.production p (3*n) a)
  rw [launch,show 3*n+3=3*(n+1) by omega,launch] at e
  rw [duration p l z]
  omega

theorem measured (p : CTS.Program) (l : w.length<n) (z : w≠[]) (v : Word) (m : Nat) :
    chain p (trace p w) (offset w n v) m ↔ ∃t,report p (Queue.install p (3*n) v) m t := by
  induction m generalizing n v with
  | zero =>
    constructor
    · intro h
      cases h with
      | terminal b =>
        have d := unique (codeAt p (Nat.le_of_lt l) v) b
        cases v with
        | nil => exact ⟨_,.finish ((Queue.last ..).mpr ⟨rfl,rfl⟩)⟩
        | cons _ _ => contradiction
    rintro ⟨t,r⟩
    cases r with
    | finish e =>
      cases v with
      | nil => exact .terminal (codeAt p (Nat.le_of_lt l) [])
      | cons a u => have := ((Queue.step ..).mp e).1;contradiction
  | succ m ih =>
    constructor
    · intro h
      cases h with
      | next b _ c =>
        have d := unique (codeAt p (Nat.le_of_lt l) v) b
        cases v with
        | nil => contradiction
        | cons a u =>
          obtain rfl := Option.some.inj d
          rw [(next p l z a u).2] at c
          obtain ⟨t,e⟩ := (ih (n:=n+1) (by omega) _).mp c
          rw [←advance] at e
          exact ⟨_,.advance ((Queue.step ..).mpr ⟨rfl,rfl⟩) e⟩
    rintro ⟨t,r⟩
    cases r with
    | advance e a =>
      cases v with
      | nil => have := ((Queue.last ..).mp e).1;contradiction
      | cons b u =>
        obtain ⟨_,rfl⟩ := (Queue.step ..).mp e
        rw [advance] at a
        refine .next (codeAt p (Nat.le_of_lt l) (b::u)) (next p l z b u).1 ?_
        rw [(next p l z b u).2]
        exact (ih (n:=n+1) (by omega) _).mpr ⟨_,a⟩

end Rule30.TrackLyric.West.Shadow
