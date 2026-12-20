import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A ray records inverse-time carries. The adjacent ray has a periodic binary derivative, so its least period divides twice any previous period.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

abbrev Ray := Nat → Carry

def move (a : Ray) (b : Bool) : Ray
  | 0 => (a 0).next b
  | t+1 => (a (t+1)).next (move a b t).bit

def clock (t : Nat) : Carry := history[t%12]?.getD cold

def ray (x : Tape) : Nat → Ray
  | 0 => clock
  | n+1 => move (ray x n) (x n)

def Cycle (a : Ray) (d : Nat) := ∀t,a (t+d)=a t
def Legal (a : Ray) := ∀t,a (t+1)=warm → a t=hot

variable {a : Ray} {b : Bool} {d : Nat}

theorem initial : Cycle clock 12 := by
  intro t
  simp [clock]

theorem initialLegal : Legal clock := by
  have g (j : Fin 12) : clock (j.val+1)=warm → clock j.val=hot := by
    decide +revert +kernel
  intro t
  have e := g ⟨t%12,Nat.mod_lt _ (by decide)⟩
  simp only [clock,Nat.mod_mod,Nat.mod_add_mod] at e
  exact e

theorem laterLegal : Legal (move a b) := by
  intro t
  rw [move]
  cases a (t+1) <;> cases move a b t <;> decide

theorem openBit (a : Ray) (b : Bool) (t : Nat) :
    (move a b t).opened=((move a b t).bit || (a t).bit) := by
  have g (u : Carry) (v : Bool) : (u.next v).opened=((u.next v).bit || u.bit) := by
    cases u <;> cases v <;> rfl
  cases t <;> exact g _ _

theorem derivative (a : Ray) (b : Bool) (t : Nat) :
    (move a b (t+1)).bit=((move a b t).bit ^^ (a (t+1)).opened) := by
  rw [move]
  cases (a (t+1)) <;> cases (move a b t) <;> rfl

theorem unique (a b : Carry) (h : a.bit=b.bit) (e : a.opened=b.opened) : a=b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem doubled (h : Cycle a d) (b : Bool) : Cycle (move a b) (d+d) := by
  let s := move a b
  have g (t : Nat) : ((s (t+d)).bit ^^ (s t).bit)=((s d).bit ^^ (s 0).bit) := by
    induction t with
    | zero => rw [Nat.zero_add]
    | succ t ih =>
      rw [show t+1+d=t+d+1 by omega,←ih]
      unfold s
      rw [derivative,derivative,show t+d+1=t+1+d by omega,h]
      cases (move a b (t+d)).bit <;> cases (move a b t).bit <;>
        cases (a (t+1)).opened <;> rfl
  intro t
  have p : (s (t+(d+d))).bit=(s t).bit := by
    rw [←Nat.add_assoc]
    have e := (g (t+d)).trans (g t).symm
    have q (x y z : Bool) : (x ^^ y)=(y ^^ z) → x=z := by
      cases x <;> cases y <;> cases z <;> decide
    exact q _ _ _ e
  apply unique _ _ p
  rw [openBit,openBit,show (move a b (t+(d+d))).bit=_ from p,←Nat.add_assoc,h,h]

theorem period (x : Tape) (n : Nat) : ∃d,0<d ∧ Cycle (ray x n) d := by
  induction n with
  | zero => exact ⟨12,by decide,initial⟩
  | succ n ih =>
    obtain ⟨d,l,h⟩ := ih
    exact ⟨d+d,by omega,doubled h _⟩

theorem legal (x : Tape) (n : Nat) : Legal (ray x n) := by
  cases n
  · exact initialLegal
  exact laterLegal

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
