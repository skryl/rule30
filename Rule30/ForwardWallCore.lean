import Rule30.RingPhysical

/-!
An eight-tick operation on two target cells and two scratch cells.
The low end is driven by an equal pair of bits that both change every tick.
All four data bits and both control bits are independent at a ready phase.
-/
namespace Rule30.ForwardWall
open RingScan

/-- The first five bits, counting the second copy of the equal bit first. -/
structure Head where
  c : Bool
  b : Bool
  d : Bool
  g : Bool
  a : Bool
  deriving DecidableEq, Repr

structure Data where
  y : Bool
  z : Bool
  u : Bool
  v : Bool
  deriving DecidableEq, Repr

structure Word where
  h : Head
  p : Data
  deriving DecidableEq, Repr

structure State where
  mode : Bool
  hand : Bool
  p : Data
  deriving DecidableEq, Repr

def Head.tick (h : Head) : Head :=
  ⟨!h.c, h.b ^^ h.c, h.d ^^ (h.b || h.c), h.g ^^ (h.d || h.b), h.a ^^ (h.g || h.d)⟩

def Word.tick (w : Word) : Word :=
  ⟨w.h.tick, w.p.y ^^ (w.h.a || w.h.g), w.p.z ^^ (w.p.y || w.h.a),
    w.p.u ^^ (w.p.z || w.p.y), w.p.v ^^ (w.p.u || w.p.z)⟩

def Word.after (w : Word) : Nat → Word
  | 0 => w
  | n+1 => (w.after n).tick

def Head.after (h : Head) : Nat → Head
  | 0 => h
  | n+1 => (h.after n).tick

theorem Word.head (w : Word) (n : Nat) : (w.after n).h=w.h.after n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after,tick,Head.after,ih]

theorem Word.add (w : Word) (n m : Nat) : w.after (n+m)=(w.after n).after m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,after,ih,after]

def Head.ready (h : Head) := h.c=false ∧ h.b=(!h.g) ∧ h.d=false

/-- All phases of either control cycle reach a ready state in the next eight ticks. -/
def Head.delay (h : Head) :=
  match h.c, h.b, h.d, h.g with
  | false, false, false, false => 6
  | true, false, false, false => 5
  | false, true, true, false => 4
  | true, true, false, true => 3
  | false, false, true, false => 2
  | true, false, true, true => 1
  | false, true, false, false => 0
  | true, true, true, true => 7
  | true, true, false, false => 5
  | false, false, true, true => 4
  | true, false, true, false => 3
  | false, true, false, true => 2
  | true, true, true, false => 1
  | false, false, false, true => 0
  | true, false, false, true => 7
  | false, true, true, true => 6

theorem Head.align (h : Head) : h.delay<8 ∧ (h.after h.delay).ready := by
  rcases h with ⟨c,b,d,g,a⟩
  cases c <;> cases b <;> cases d <;> cases g <;> simp [delay,ready,after,tick]

def State.word (r : State) : Word := ⟨⟨false,!r.mode,false,r.mode,r.hand⟩,r.p⟩

def Word.state (w : Word) : State := ⟨w.h.g,w.h.a,w.p⟩

theorem State.decode (r : State) : r.word.state=r := rfl

theorem Word.encode (w : Word) (h : w.h.ready) : w.state.word=w := by
  rcases w with ⟨⟨c,b,d,g,a⟩,p⟩
  simp [Head.ready] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  rfl

def Data.get (p : Data) (s : Bool) := if s then p.z else p.y

def Data.flip (p : Data) (s : Bool) : Data :=
  if s then { p with z := !p.z } else { p with y := !p.y }

def State.address (r : State) := r.hand ^^ r.mode

def State.next (r : State) : State :=
  let p := r.p
  let s := r.address
  let u := p.u ^^ (if r.mode then false else if r.hand then p.y == p.z else !p.z)
  let v := p.v ^^ (if r.mode then
                    (if r.hand then !(p.y && p.z) else p.y || !p.z)
                  else if r.hand then p.z ^^ (p.y && !p.u) else if p.y then !p.z else p.u)
  ⟨r.mode,!r.hand,p.y ^^ !s,p.z ^^ s,u,v⟩

def State.advance (r : State) : Nat → State
  | 0 => r
  | n+1 => (r.advance n).next

def Data.scratch (p : Data) (s : Bool) := if s then p.v else p.u

/-- Scratch bit V in just one case, U in the other three. -/
def State.port (r : State) := r.mode && r.hand

def State.mask (r : State) :=
  if r.mode then true else r.hand ^^ r.p.get r.address

/-- The last write used the opposite address. -/
def State.result (r : State) :=
  r.p.scratch r.port ^^ (r.p.get (!r.address) ^^ r.mask)

theorem State.address_next (r : State) : r.next.address=(!r.address) := by
  rcases r with ⟨m,h,p⟩
  cases m <;> cases h <;> rfl

theorem State.write (r : State) :
    r.next.p.get r.address=(!r.p.get r.address) ∧
    r.next.p.get (!r.address)=r.p.get (!r.address) := by
  rcases r with ⟨m,h,p⟩
  cases m <;> cases h <;> simp [next,Data.get,address]

theorem State.swap (r : State) :
    let r' := { r with hand := !r.hand }
    r'.address=(!r.address) ∧ r'.next.p.y=(!r.next.p.y) ∧ r'.next.p.z=(!r.next.p.z) := by
  rcases r with ⟨m,h,p⟩
  cases m <;> cases h <;> simp [next,address]

theorem State.used (r : State) :
    r.next.result=(r.next.p.scratch r.next.port ^^ (r.next.p.get r.address ^^ r.next.mask)) := by
  rw [result,address_next,Bool.not_not]

theorem State.sensitive (r : State) :
    let r' := { r with p := r.p.flip (!r.address) }
    r'.port=r.port ∧ r'.mask=r.mask ∧ r'.result=(!r.result) := by
  rcases r with ⟨m,h,p⟩
  cases m <;> cases h <;>
    simp [port,mask,result,address,Data.get,Data.flip,Data.scratch,Bool.not_xor,Bool.xor_not]

theorem State.physical (r : State) :
    (r.word.after 2).h.a=(!r.address) ∧
    (r.word.after 4).p.scratch r.port=r.result ∧
    r.word.after 8=r.next.word := by
  rcases r with ⟨m,h,⟨y,z,u,v⟩⟩
  cases m <;> cases h <;> cases y <;> cases z <;> cases u <;> cases v <;> decide +kernel

theorem State.advance_add (r : State) (n m : Nat) :
    r.advance (n+m)=(r.advance n).advance m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,advance,ih,advance]

theorem State.schedule (r : State) (n : Nat) :
    r.word.after (8*n)=(r.advance n).word := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Word.add,ih,advance]
    exact (physical _).2.2

theorem State.twice (r : State) :
    r.next.next.p.y=(!r.p.y) ∧ r.next.next.p.z=(!r.p.z) := by
  rcases r with ⟨m,h,p⟩
  cases m <;> cases h <;> simp [next,address]

theorem State.back (r : State) : r.advance 8=r := by
  rcases r with ⟨m,h,⟨y,z,u,v⟩⟩
  cases m <;> cases h <;> cases y <;> cases z <;> cases u <;> cases v <;> decide +kernel

theorem State.restored (r : State) : r.word.after 64=r.word := by
  rw [show 64=8*8 by rfl,schedule,back]

theorem State.reduced (r : State) (n : Nat) :
    r.advance (n%8)=r.advance n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<8
    · rw [Nat.mod_eq_of_lt h]
    rw [show n=8+(n-8) by omega,Nat.add_mod_left,advance_add,back,ih _ (by omega)]

end Rule30.ForwardWall
