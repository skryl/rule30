import Rule30.SuccinctWestCubeAlarm

/-! The live pair at site −2 drives the negated triple at site −1.
The triple reaches the stationary receiver and continues east. -/
namespace Rule30.Succinct.West.Wave.Cube
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 3000000
attribute [local irreducible] Rule30.run

variable {x y : Row} {u v e : Bool} {k : Nat}

theorem wires (h : Ready x k u v e) :
    run x (date k-2) (-2)=(v && e) ∧
    run x (date k-1) (-1)=(!(u && v && e)) ∧
    run x (date k) 0=(u && v && e) ∧
    run x (date k+1) 1=(u && v && e) ∧ run x (date k+2) 2=(u && v && e) := by
  have c : ∀u v e,(evolve (near u v e) 14).testBit 0=(v && e) ∧
      (evolve (near u v e) 15).testBit 0=(!(u && v && e)) := by decide +kernel
  have a (i : Nat) (l : 1≤i) (r : i<5) : run x (date k) ↑i=false := by
    rw [wordAt h i r,decide_eq_false (by omega),Bool.and_false]
  have b := (receive h).1
  have f : run x (date k+1) 1=(u && v && e) := by
    rw [Rule30.run,step]
    change localRule (run x (date k) 0) (run x (date k) ↑(1:Nat))
      (run x (date k) ↑(2:Nat))=_
    rw [b,a _ (by decide) (by decide),a _ (by decide) (by decide)]
    simp [localRule]
  have g : run x (date k+2) 2=(u && v && e) := by
    have low (i : Nat) (l : 1≤i) (r : i≤2) : run x (date k+1) ↑(i+1:Nat)=false := by
      rw [Rule30.run,step,show ↑(i+1:Nat)-1=(↑i:Int) by omega,
        show ↑(i+1:Nat)+1=(↑(i+2:Nat):Int) by omega,
        a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega)]
      rfl
    rw [Rule30.run,step]
    change localRule (run x (date k+1) 1) (run x (date k+1) ↑(1+1:Nat))
      (run x (date k+1) ↑(2+1:Nat))=_
    rw [f,low _ (by decide) (by decide),low _ (by decide) (by decide)]
    simp [localRule]
  refine ⟨?_,?_,b,f,g⟩
  · rw [show date k-2=17152*k+(49+14) by unfold date;omega]
    exact (result h 14 0 (by decide) (by decide)).trans (c u v e).1
  rw [show date k-1=17152*k+(49+15) by unfold date;omega]
  exact (result h 15 0 (by decide) (by decide)).trans (c u v e).2

/-- An independent test of the local dependence. The actual computation
uses the original row throughout. -/
theorem pairDrives (h : Ready x k u v e)
    (a : ∀i : Int,-2<i → i≤2 → y i=run x (date k-2) i) :
    run y 2 0=(y (-2) ^^ (v && e) ^^ (u && v && e)) := by
  have f := (receive h).1
  have b := (wires h).1
  rw [show date k=date k-2+2 by unfold date;omega,run_add] at f
  let z := run x (date k-2)
  have g (i : Int) (l : 0≤i) (r : i≤1) : step y i=step z i := by
    rw [step,step,a _ (by omega) (by omega),a _ (by omega) (by omega),
      a _ (by omega) (by omega)]
  rw [Rule30.run,Rule30.run,Rule30.run] at f ⊢
  change step (step z) 0=_ at f
  change z (-2)=_ at b
  change step (step y) 0=_
  rw [step,g 0 (by decide) (by decide),g (0+1) (by decide) (by decide),←f]
  change localRule (step y (-1)) (step z 0) (step z 1)=
    (y (-2) ^^ (v && e) ^^ localRule (step z (-1)) (step z 0) (step z 1))
  have m : step y (-1)=(y (-2) ^^ (v && e) ^^ step z (-1)) := by
    change localRule (y (-2)) (y (-1)) (y 0)=
      (y (-2) ^^ (v && e) ^^ localRule (z (-2)) (z (-1)) (z 0))
    rw [a (-1) (by decide) (by decide),a 0 (by decide) (by decide),b]
    simp [localRule,z,←Bool.xor_assoc]
  rw [m]
  simp [localRule,Bool.xor_assoc]

end Rule30.Succinct.West.Wave.Cube
