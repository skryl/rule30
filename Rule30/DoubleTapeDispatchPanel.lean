import Rule30.DoubleTapeDispatchFeedback
import Rule30.DoubleTapeWaveInput

/-! The actual terminal borrow of an arbitrary operand selects
which live register increments forever. The command and its
temporal reply can be read on the same finite installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
open Direction.Cascade (Armed)
set_option Elab.async false

def Launch (x : Row) (j : Int) (q : Bool) :=
  (∀ i<j, x i=Direction.Cascade.profile j i) ∧ x j=q ∧ x (j+1)=true

variable {x : Row} {j : Int} {q : Bool} {b n m d : Nat}

theorem Launch.tail (h : Launch x j q) : Tail x j :=
  Direction.Cascade.profile.train h.1 h.2.2

theorem Launch.running (h : Launch x j q) : Running x j q := by
  rw [←h.2.1]
  exact recurrent h.tail

theorem Launch.moved (h : Launch x j q) (u : Int) : Launch (shift x u) (j-u) q := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [shift,h.1 _ (by omega),Direction.Cascade.profile,Direction.Cascade.profile,
      show i+u-j=i-(j-u) by omega]
  · rw [shift,Int.sub_add_cancel,h.2.1]
  rw [shift,show j-u+1+u=j+1 by omega,h.2.2]

def Finished (x : Row) (j : Int) (b : Nat) (u : Bool) :=
  let w := Direction.Cascade.width b
  x j=u ∧ Direction.Cascade.opening x j w=b ∧
  Direction.Cascade.closing x j w+u.toNat=b+4^w*(Direction.Cascade.last x j w).toNat ∧
  Launch (frame x (8*w)) (edge j w) (u && decide (b=0))

theorem operate (low : ∀ i<j, x i=Direction.Cascade.stream j (operand b) i)
    (guard : x (j+1)=true) (input : x j=q) : Finished x j b q := by
  have trains := Direction.Cascade.stream.train low guard
  have first := trains 0
  rw [List.replicate_zero,List.append_nil] at first
  have out := first.correct
  have count : (operand b).length=Direction.Cascade.width b := Direction.Cascade.digits.length _ _
  have value : Direction.Cascade.value (operand b)=b :=
    Direction.Cascade.digits.valueOf _ _ (Direction.Cascade.width.fits b)
  rw [count,value,input] at out
  have next := ((trains 1).tail (k:=(operand b).length) (by rw [List.length_append];omega)).1
  rw [List.drop_left,count] at next
  have stage : Direction.Cascade.Stage
      (frame x (8*Direction.Cascade.width b)) (j-16*Direction.Cascade.width b-16) 0 := next.1
  have e := consume low
  rw [count] at e
  refine ⟨input,out.1,out.2.2,e,out.2.1,?_⟩
  have a := stage.2
  rw [show j-16*Direction.Cascade.width b-16+17=edge j (Direction.Cascade.width b)+1 by
    unfold edge;omega] at a
  exact a

theorem panel (h : Armed x (operand b) n m) (le : n≤m) :
    Launch (answer x b n) (line b) (decide (n=m ∧ b=0)) := by
  obtain ⟨tail,eq⟩ := armed h le
  have guard := tail.head.2
  rw [show line b-16+17=line b+1 by omega] at guard
  exact ⟨armedProfile h le,eq,guard⟩

def entrance (d b n : Nat) := line b-(8080*n-8*d)

theorem machine (d b n m : Nat) (e : Enough d b n) (le : n≤m) :
    let x := Wave.source d b n m
    let q := decide (n=m ∧ b=0)
    Received x d q ∧ Running (answer x b n) (entrance d b n) q := by
  refine ⟨Wave.source.receive _ _ _ _ e le,?_⟩
  dsimp only
  rw [answer,Wave.source,mounted,move]
  exact ((panel (b:=b) (Direction.Cascade.timed.ready _ _ _) le).moved _).running

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
