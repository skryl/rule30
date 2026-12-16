import Rule30.QueueDialBraidZero

/-! One pair of masks per size and stage. At every size the same
tests run on all four inputs on every ordinary tick from launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Ruler (frame)
open Square (machine)

variable (n : Nat) (x y : Bool) (d : Nat)

theorem fullPass :
    iterateSource CTS.next (start (n+1) x y) (size (n+1))=start n x y ∧
    (state (n+1) x y (size (n+1))).tape=(tape n x y) :=
  ⟨round n x y,congrArg CTS.Config.tape (round n x y)⟩

theorem exactRead (q : x≠y) (l : d≤2) :
    let t := tick n x y d
    let z := encoding.row (tape n x y)
    let c := clock n x y
    read n d (frame z t)=true ∧ (∀u<t,read n d (frame z u)=false) ∧
    ∀j v,Binary.parse c 3 (frame z t) j v=true ↔ index n d=j ∧ v=word d := by
  rw [placed]
  exact ⟨(first n x y d q l).1,(first n x y d q l).2,actual n x y q d l⟩

theorem exactStop (q : x≠y) :
    let t := tick n x y 2
    let z := encoding.row (tape n x y)
    read n 2 (frame z t)=true ∧ (∀u<t,read n 2 (frame z u)=false) ∧
    CTS.halted (state n x y (index n 2)) ∧
    ∀i<index n 2,¬CTS.halted (state n x y i) :=
  ⟨(exactRead n x y 2 q (Nat.le_refl _)).1,(exactRead n x y 2 q (Nat.le_refl _)).2.1,
    terminal _ _ _ q 2 (Nat.le_refl _),before _ _ _⟩

theorem decision (l : d≤2) :
    (∃t,read n d (frame (encoding.row (tape n x y)) t)=true) ↔
    Halts CTS.next CTS.halted (start n x y) := by
  rw [placed,answer]
  constructor
  · rintro ⟨t,g⟩ rfl
    rw [silent] at g;contradiction
  intro q
  exact ⟨_,(first n x y d q l).1⟩

theorem minimum (q : x≠y) (l : d≤2) {F : Reach.Movie → Prop}
    (h : Reach.first (clock n x y) F (tick n x y d)) :
    ¬Reach.above ((clock n x y).tap (rank n d)) F := by
  rw [←threshold n x y d l]
  apply Reach.required _ _ _ _ (bound _ _ _ _)
  rwa [when _ _ _ q _ l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
