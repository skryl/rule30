import Rule30.TwoSixValveFixedSimulation

/-!
Literal positions of the two tests and the final gate.
The counterfactual changes one raw cell after instruction
one, independently of any later observations.
-/
namespace Rule30.Two.Six.Valve.Rotor.Fixed

theorem operands (x y : Nat) :
    let r := run (encoder.row (input x y)) 6
    r 6=true ∧ r 7=positive y ∧ r 8=(!positive x) := by
  rw [physical]
  have h := (ready x y)
  have e := (Rotor.ready x y).head.first
  have a : run (source x y) 6 6=Ruler.frame (row x y) 6 0 :=
    h.same (t:=6) (j:=0) (by unfold Checkpoint;omega) (by decide)
  have b : run (source x y) 6 7=Ruler.frame (row x y) 6 1 :=
    h.same (t:=6) (j:=1) (by unfold Checkpoint;omega) (by decide)
  have c : run (source x y) 6 8=Ruler.frame (row x y) 6 2 :=
    h.same (t:=6) (j:=2) (by unfold Checkpoint;omega) (by decide)
  exact ⟨a.trans e.1,b.trans e.2.1,c.trans e.2.2⟩

theorem local_gate (x y : Nat) (e : Bool) :
    trial (encoder.row (input x y)) e 7 7=((positive x ^^ e) && !positive y) := by
  let u := run (encoder.row (input x y)) 6
  have g : ∀ a b e : Bool,
      localRule true b (if e then !(!a) else !a)=((a ^^ e) && !b) := by decide
  obtain ⟨k,p,q⟩ := operands x y
  change localRule (Edit u e 6) (Edit u e 7) (Edit u e 8)=_
  have a : Edit u e 6=u 6 := by cases e <;> rfl
  have b : Edit u e 7=u 7 := by cases e <;> rfl
  have c : Edit u e 8=(if e then !u 8 else u 8) := by cases e <;> rfl
  rw [a,b,c]
  unfold u
  rw [k,p,q,g]

theorem relevant (x y : Nat) (z : y=0) :
    detector.eventually (encoder.row (input x y)) ↔
      ¬∃ t, detector.fires (trial (encoder.row (input x y)) true t) := by
  rw [←correct,halts]
  subst y
  simp [changed_exit]
  omega

end Rule30.Two.Six.Valve.Rotor.Fixed
