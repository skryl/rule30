import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMachine

/-!
A one-bit width mark. All lower rays stay unchanged and the marked ray stays inverted.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A single initial bit, selected by the public capacity. -/
def change (x : Row) (F : Nat) : Row :=
  fun z => if z= -908-↑F then !x z else x z

variable {x : Row} {t q F : Nat}

theorem inner (x : Row) (F t : Nat) (z : Int) (l : site t F<z) :
    Rule30.run (change x F) t z=Rule30.run x t z := by
  induction t generalizing z with
  | zero =>
    unfold site at l
    rw [Rule30.run,Rule30.run,change,if_neg (by omega)]
  | succ t ih =>
    unfold site at *
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem lower (x : Row) (t : Nat) (l : q<F) :
    layer (change x F) t q=layer x t q :=
  inner _ _ _ _ (by unfold site;omega)

theorem differs (x : Row) (F t : Nat) :
    layer (change x F) t F=(!layer x t F) := by
  induction t with
  | zero =>
    simp [layer,site,Rule30.run,change]
  | succ t ih =>
    have a := inner x F t (site (t+1) F) (by unfold site;omega)
    have b := inner x F t (site (t+1) F+1) (by unfold site;omega)
    unfold layer at *
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,a,b,
      show site (t+1) F-1=site t F by unfold site;omega,ih]
    unfold localRule
    cases Rule30.run x t (site t F) <;>
      cases (Rule30.run x t (site (t+1) F) || Rule30.run x t (site (t+1) F+1)) <;> rfl

theorem exactly (x : Row) (t F : Nat) :
    Split (layer (change x F) t) (layer x t) F := by
  refine ⟨fun _ l => lower _ _ l,?_⟩
  rw [differs]
  cases layer x t F <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
