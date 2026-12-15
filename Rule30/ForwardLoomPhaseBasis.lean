import Rule30.ForwardLoomPhaseChoice

/-! Choose a single calibrated raw reference for each chronological
length. It sees neither operand, the leading letter nor the tape. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue renaming body → digit

open Duel (address raw size sense)
open Focus.Path (seed)

def gap := 2147483632
def adjust (N : Nat) := (seed program).align (address N+1)
  (launch (address N) [true]) gap (2^(address N-3)) (sense N)
def shift (N : Nat) := adjust N+gap
def basis (N : Nat) := Focus.age (seed program) (shift N)

theorem difference (m n : Nat) : launch 0 (raw m n true)=launch 0 (raw m n false)+gap := by
  have a := ForwardLoom.Weights.initial m n true
  have b := ForwardLoom.Weights.initial m n false
  rw [ForwardLoom.Weights.inputBit,if_pos rfl] at a
  rw [ForwardLoom.Weights.inputBit,if_neg (by decide)] at b
  unfold gap
  omega

theorem both (N : Nat) :
    let c := seed program
    let a := address N
    c.row (adjust N+launch a [true]) (c.tap (a+1))=(!sense N) ∧
    c.row (shift N+launch a [true]) (c.tap (a+1))=sense N := by
  have d : gap*2^(address N-3)=2^(address N+1)*134217727 := by
    calc
      _ = 2^(address N-3)*2^4*134217727 := by unfold gap;omega
      _ = _ := by rw [←Nat.pow_add,show address N-3+4=address N+1 by unfold address;omega]
  exact (seed program).pair _ _ _ _ _ _ d (by decide)

private theorem high (a : Nat) (w : Bits) :
    launch a (true::w)=launch a [true]+2^(a+2)*(2*digit w) := by
  rw [launch,launch,show true::w=[true]++w from rfl,
    Rotor.Front.Pair.Compass.Queue.extend a [true] w, Nat.add_right_comm]
  rw [Rotor.Front.Pair.Compass.Queue.limit,List.length_cons,List.length_nil,
      show a+3*(0+1)=a+2+1 by omega,Nat.pow_succ 2 (a+2),Nat.mul_assoc]

theorem level (N r : Nat) (w : Bits) :
    let c := seed program
    let a := address N
    c.row (r+launch a (true::w)) (c.tap (a+1))=c.row (r+launch a [true]) (c.tap (a+1)) := by
  dsimp only
  rw [high,←Nat.add_assoc]
  exact (seed program).periodic _ _ _ _ ((seed program).decrease _)

theorem separation (N u z : Nat) (w : Bits) (a : u+gap+z=launch (address N) (true::w)) :
    let c := basis N
    let p := c.tap (address N+1)
    c.row (u+z) p=(!sense N) ∧ c.row (u+gap+z) p=sense N := by
  dsimp only [basis]
  rw [Focus.aged,Focus.aged,Focus.location,
    show shift N+(u+z)=adjust N+(u+gap+z) by unfold shift;omega,a,
    level N (adjust N) w,level N (shift N) w]
  exact both N

end Rule30.SparseTag.Tuned
