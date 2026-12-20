import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderSubtract

/-!
Compare two arbitrary-width numbers by forming their modular
difference bit by bit. The live zero-test accumulator is the
enable for a fresh pair of operands on the same orbit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Commands (Op)
set_option maxRecDepth 5700
set_option maxHeartbeats 2400000

def compare (w v : Word) :=
  openWord (reverseOperand w)++(short (reverseOperand w)++carryIn v)
def board (w v : Word) := install (compare w v)
def testAt (w : Word) := 6+6*w.length
def finish (w v : Word) := testAt w+3+6*v.length

variable {w v : Word}

theorem sizeCompare (w v : Word) : (compare w v).length=finish w v := by
  have a : (openWord (reverseOperand w)).length=6 := (table _ false false).1
  unfold compare carryIn finish testAt
  rw [List.length_append,List.length_append,a,shortLength,size,List.length_append,
    Adder.size,(complement w).1,show bridge.length=3 by rfl]
  omega

theorem active (ne : w≠[]) (v : Word) :
    let x := board w v
    let t := testAt w
    digits x 6 w.length=
      (if first w<second w then 2^w.length+first w-second w else first w-second w) ∧
    Slot x t (carryIn v) (entry false (decide (first w≠second w))) := by
  have a : Slot (board w v) 0
      (openWord (reverseOperand w)++(short (reverseOperand w)++carryIn v))
      (entry false false) := ready _
  obtain ⟨d,g⟩ := a.subtraction ne
  exact ⟨d,g⟩

theorem branch (ne : w≠[]) (v : Word) :
    let x := board w v
    let t := testAt w
    flag x t=decide (first w≠second w) ∧
    flag x (t+3)=decide (first w=second w) ∧
    upper x (t+3) v.length=first v+second v+(decide (first w=second w)).toNat ∧
    upper (alter x t 8 (!(flag x t))) 3 v.length≠upper x (t+3) v.length := by
  have a := (active ne v).2
  refine ⟨a.issue.1,?_,?_,a.flipped⟩
  · simpa using a.issue.2.1
  simpa using a.issue.2.2

theorem touch (ne : w≠[]) (v : Word) (d : Bool) :
    let x := board w v
    let t := testAt w
    let i : Int := 8-↑t
    let y := Guard.trial x t i d
    y i=d ∧ (∀j,j≠i → y j=Rule30.run x t j) ∧
    Rule30.run y 3 (i-3)=(!d) ∧
    upper (alter x t 8 d) 3 v.length=first v+second v+(!d).toNat :=
  (active ne v).2.change d

theorem blank (l : List Op) : Rule30.Pulse.Blank (install l) 6 := by
  intro i a
  rw [install,if_neg (by omega),decide_eq_false (by omega)]

theorem exterior (l : List Op) (a : 3∣l.length) (i : Int)
    (z : i≤ -(↑(36*l.length:Nat):Int)) : install l i=Three.wall i := by
  have p : Carrier.Agree 0 (Carrier.ray (install l) l.length) Three.wall := by
    have g : Slot (install l) 0 (l++[]) (entry false false) := by simpa using ready l
    have r := g.run
    have s : Joint (Carrier.ray (Carrier.ray (install l) 0) l.length) []
        (l.foldl tick (entry false false)) := r
    rw [←Carrier.add,Nat.zero_add] at s
    exact s.west.left
  have f : Three.Tail (Carrier.ray (install l) l.length) 0 (0+l.length) := by
    intro k _
    rw [Three.edge,Three.fixed (by omega)]
    exact p _ (by omega)
  have e := Three.rewindTail f (-i).toNat (by omega)
  simp only [Three.edge,Carrier.ray,Rule30.run,Int.natCast_zero,Int.sub_zero,
    show -(↑(-i).toNat:Int)=i by omega] at e
  exact e

theorem west (w v : Word) (i : Int) (z : i≤ -(↑(36*finish w v:Nat):Int)) :
    board w v i=Three.wall i := by
  apply exterior
  · rw [sizeCompare];unfold finish testAt;omega
  rwa [sizeCompare]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
