import Rule30.PentaTollEyeLatchTrail

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Two.Feedback
open Five (Held State packet)
open Station (Mode Card)
set_option Elab.async false
variable {x y z : Row} {q b r u : Bool}

/-- After recovery, the second instruction computes XOR. A simultaneous
change of both inputs is forgotten on the protected half-line. -/
theorem fold (a : Held x ((card true).slot.load z) (address q b))
    (d : Held y ((card true).slot.load z) (address (!q) (!b))) :
    ∀i : Int, i < -4699 → run x 10205 i=run y 10205 i := by
  intro i h
  have c : change true (!q) (!b)=change true q b := by cases q <;> cases b <;> decide
  have e := dispatch true q b a
  have f := dispatch true (!q) (!b) d
  rw [c] at f
  have g := agreement e f (i+4707) (by omega)
  rwa [coordinate,coordinate,show (-4707:Int)+(i+4707)=i by omega] at g

/-- A change at the east port on the second pass must also be traceable
to the original input if all other sites were identical initially. -/
theorem second (s : isolated x y)
    (covered : ∀i, 133≤i → i<166 → run x 138643 i=run y 138643 i)
    (d : run x 138730 220≠run y 138730 220) :
    ∃i j, 0≤i ∧ i<8 ∧ 166≤j ∧ j≤307 ∧
      Trail x y i 138643 j ∧
      Trail (run x 138643) (run y 138643) j 87 220 := by
  exact transportAt 138643 s covered d

end Rule30.Penta.Toll.EyeLatch
