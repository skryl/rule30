import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftForward

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The column formulation agrees with Profile.walk at every finite depth. Unboundedly many exact returns suffice to force equality of the infinite boundary histories.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def crop (a : Ray) (t : Nat) : Nat → Trace
  | 0 => []
  | n+1 => a t::crop a (t+1) n

variable {a : Ray} {b c : Bool} {t k i n : Nat} {x : Tape}

theorem cropCross (h : move a b t=(a t).next c) (k : Nat) :
    Profile.cross (crop a t k) c=crop (move a b) t k := by
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    rw [crop,Profile.cross,crop,←h]
    exact congrArg _ (ih (t:=t+1) (c:=(move a b t).bit) rfl)

theorem cropJoin (a : Ray) (t n k : Nat) :
    crop a t (n+k)=crop a t n ++ crop a (t+n) k := by
  induction n generalizing t with
  | zero => simp [crop]
  | succ n ih =>
    rw [Nat.succ_add,crop,crop,List.cons_append,ih,show t+1+n=t+(n+1) by omega]

theorem cropClock (k : Nat) : crop clock 0 (12*k)=stack k := by
  have e (k t : Nat) : crop clock (t+12) k=crop clock t k := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => rw [crop,crop,initial,show t+12+1=t+1+12 by omega,ih]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,cropJoin,e,ih]
    rfl

theorem rays (x : Tape) (n k : Nat) :
    walk (stack k) x n=crop (ray x n) 0 (12*k) := by
  induction n with
  | zero => exact (cropClock k).symm
  | succ n ih =>
    rw [walk,ih,ray]
    exact cropCross rfl _

theorem sees {a q : Ray} {t : Nat} (h : crop a t k=crop q t k) (l : i<k) :
    a (t+i)=q (t+i) := by
  induction i generalizing k t with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact (List.cons.inj h).1
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [show t+(i+1)=t+1+i by omega]
      exact ih (t:=t+1) (k:=k) (List.cons.inj h).2 (by omega)

/-- A single physical word returns Q exactly at arbitrarily deep prewindings. -/
def Returns (x : Tape) (n : Nat) :=
  ∀m,∃k,m≤k ∧ walk (stack k) x n=stack k

theorem boundary (h : Returns x n) : ray x n=clock := by
  funext t
  obtain ⟨k,l,q⟩ := h (t+1)
  rw [rays,←cropClock] at q
  simpa using sees q (i:=t) (by omega)

theorem all (h : Returns x n) (k : Nat) : walk (stack k) x n=stack k := by
  rw [rays,boundary h,cropClock]

theorem outlet (h : move a b t=(a t).next (x 0)) (k : Nat) :
    Repeat.unscan (crop a t (k+1)) x 0=(move a b (t+k)).bit := by
  induction k generalizing x t with
  | zero => rw [crop,Repeat.unscan,Nat.add_zero t,h];rfl
  | succ k ih =>
    rw [crop,Repeat.unscan,show t+(k+1)=t+1+k by omega]
    apply ih
    rw [move,h];rfl

theorem lastPulse (x : Tape) (i : Nat) :
    reserve 1 x i=(ray x (i+1) 11).bit := by
  change drop (Repeat.unscan (stack 1) x) i 0=_
  rw [Race.Guard.Stable.after,rays,ray]
  exact outlet rfl 11

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
