import Rule30.ForwardLoomParcel

namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

set_option maxRecDepth 6000

theorem clean {w : Word} {x : Nat} (g : Live.clear w x=true) : Recall.Clean w x :=
  (Live.carry g (x:=x) (fun _ _ => rfl)).1

theorem safeFront : Recall.Clean front Parcel.initial :=
  clean (by decide +kernel)

theorem safeBranch (b : Bool) : Recall.Clean (branch b) ahead :=
  clean (by cases b <;> decide +kernel)

theorem safeAlign (b flip o : Bool) : Recall.Clean (align o) (selected b flip) :=
  clean (by cases b <;> cases flip <;> cases o <;> decide +kernel)

theorem reaches (b flip o : Bool) :
    low (home ((b ^^ flip) ^^ o)) (register b flip o) := by
  rw [low]
  cases b <;> cases flip <;> cases o <;> decide +kernel

theorem firstPair : ahead.testBit 0=false ∧ ahead.testBit 1=false := by decide +kernel

theorem captured (b : Bool) :
    (data b).testBit 0=false ∧ (data b).testBit 1=false ∧ (data b).testBit 2=b := by
  cases b <;> decide +kernel

theorem frontRhythm : Rhythm front := Cycle.next (rhythm _) (rhythm _)

theorem branchRhythm (b : Bool) : Rhythm (branch b) := .pair b (rhythm _)

theorem alignRhythm (o : Bool) : Rhythm (align o) := by
  cases o
  · exact Cycle.next (Cycle.next (rhythm _) (rhythmReturn _)) (rhythmReturn _)
  exact Cycle.next (Cycle.next (Cycle.next (rhythm _) (rhythmReturn _)) (rhythmReturn _))
    (rhythmReturn _)

end Rule30.ForwardLoom.Parcel
