import Rule30.BobbinRelayRailTwinStageTurnGatedWestEight

/-!
The period-65 field and its terminal five cells regenerate within the west-only cones.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def chunk (j : Nat) := pack (fun i => west (j+16-i)) 17

theorem check : ∀j : Fin 70,(evolve (chunk j.val) 8).testBit 0=west (j.val+7) := by
  decide +kernel

theorem checkAll (j : Nat) : (evolve (chunk j) 8).testBit 0=west (j+7) := by
  by_cases h : j<70
  · exact check ⟨j,h⟩
  let k := 5+(j-5)%65
  have a : k<70 := by unfold k;omega
  have g (m : Nat) : west (j+m)=west (k+m) :=
    periodic (by omega) (by unfold k;omega) (by unfold k;omega)
  have z : chunk j=chunk k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [chunk,chunk,pack_bit,pack_bit]
    by_cases v : i<17
    · rw [show j+16-i=j+(16-i) by omega,show k+16-i=k+(16-i) by omega,g]
    rw [decide_eq_false v,Bool.false_and,Bool.false_and]
  rw [z,g]
  exact check ⟨k,a⟩

variable {x : Row} {o : Int}

theorem far (h : Wall x o) (j : Nat) :
    Rule30.run x 8 (o-1-1-↑(j+7 : Nat))=west (j+7) := by
  have a (i : Nat) (l : i<17) : (chunk j).testBit i=x (o-17-↑j+↑i) := by
    rw [chunk,pack_bit,decide_eq_true l,Bool.true_and,
      show o-17-↑j+↑i=o-1-↑(j+16-i : Nat) by omega,h]
  have v := clock _ _ _ _ a 8 0 (by decide)
  rw [show o-17-↑j+↑(0:Nat)+↑(8:Nat)=o-1-1-↑(j+7 : Nat) by omega] at v
  exact v.symm.trans (checkAll j)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
