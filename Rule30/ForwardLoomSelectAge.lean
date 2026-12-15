import Rule30.ForwardLoomSelectLaunch

/-! Two sums of per-frame weights. The hidden slot is filled by
a constant U on both branches when choosing the common time. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Focus.Path (state elapsed seed)
open Lift (raise spread one)
open Depth (group)

variable (d : Nat) (xs : Line)

def slot := 3*2^d-1
def gap := 2^(42*slot d)*4194288
def front := raise d lead++group (2^d-1)

def age := 2^(address d xs)*(1198375+2^21*Record.weights 21 Record.last (rest xs))-
    (Record.weights 42 Record.first (raise d (line xs true))+1)

theorem fixed : age d xs=launch (address d xs) (payload xs true)-launch 0 (raw d xs true) := by
  rw [age,formula,formula,raw,Lift.raw,(Record.packed _).1,payload,concatenate,(Record.packed _).2]
  change _=2^(address d xs)*(1198374+2^21*Record.weights 21 Record.last (rest xs)+1)-
    2^0*(Record.weights 42 Record.first (raise d (line xs true))+1)
  rw [show 1198374+2^21*Record.weights 21 Record.last (rest xs)+1=
    1198375+2^21*Record.weights 21 Record.last (rest xs) by omega]
  omega

theorem split (b : Bool) :
    raw d xs b=inputs (front d)++(frame (some b)++inputs (raise d (Books.tail xs))) := by
  change inputs (raise d (line xs b))=_
  rw [lineEq,show some b::Books.tail xs=[some b]++Books.tail xs from rfl,spread,spread,Lift.one]
  simp [front,inputs]

theorem difference :
    launch 0 (raw d xs true)=launch 0 (raw d xs false)+gap d := by
  have g (w : Bits) :
      digit (frame (some true)++w)=digit (frame (some false)++w)+4194288 := by
    rw [concatenate,concatenate,
      show (frame (some true)).length=(frame (some false)).length from rfl,
      show digit (frame (some true))=digit (frame (some false))+4194288 by decide]
    omega
  have f : (front d).length=slot d := by
    rw [front,List.length_append,Lift.width,Depth.count,slot,show lead.length=2 from rfl]
    have := Nat.two_pow_pos d
    omega
  rw [split,split,added,added,g,gap,Rotor.Front.Pair.Compass.Queue.limit,
    Lift.widthIn,f,show 0+3*(14*slot d)=42*slot d by omega,Nat.mul_add]
  omega

theorem lower : size d xs≤base d xs ∧ 42*slot d+31≤address d xs ∧
    base d xs≤2*size d xs ∧ 56≤size d xs := by
  have a := Lift.lower d (inner xs false)
  have h : 2^d*4≤2^d*((inner xs false).length+2) :=
    Nat.mul_le_mul_left _ (by simp [inner])
  have := Nat.two_pow_pos d
  unfold size base address index base slot
  unfold Lift.size at a ⊢
  omega

theorem ageEq : age d xs=elapsed program (raw d xs true) (index d xs) := by
  rw [fixed,elapsed,generated];rfl

theorem arrival :
    launch 0 (raw d xs true)+age d xs=launch (address d xs) (payload xs true) := by
  have h := (Focus.Path.reaches (p:=program) (path d xs true).live).2
  rw [generated] at h
  rw [ageEq]
  exact h

end Rule30.SparseTag.Select
