import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPage3
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionRegister

/-!
A command chooses any binary function of the two generated registers. The result is written by XOR into the independently chosen target, then used as a control.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Menu

theorem all (n : Nat) (l : n<16) : RowOk n := by
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15

def program (f : Op) := code (Packed.signature (fun u v => f u v ^^ (u && v)))

theorem route (f : Op) : Routes (program f) 44 (fun u _ => u) (fun _ v => v) :=
  routes _ (Packed.small _)

theorem selected (f : Op) (u v : Bool) : Reaches (program f) u v u v (f u v ^^ (u && v)) := by
  have a := all _ (Packed.small (fun u v => f u v ^^ (u && v))) u v
  rw [Packed.read] at a
  exact a

end Menu

def Evaluates (Y : Bool → Row) (o d : Int) (t m : Nat) (u v : Bool) (f : Op) :=
  ∀(i : Bool) (j : Nat),
    let x := frame (Y i) o d (epoch t (m+3)+(EpochFork.Bank.delay+12*j))
    let p := (↑(EpochFork.far u) : Int)
    let a := EpochFork.value (!i) j
    let r := a ^^ f u v
    Tandem x u v (r ^^ (u && v)) ∧ x 65=u ∧ x (↑(EpochFork.address u))=v ∧
      Act (Carrier.ray x 1) p r ∧ Act (Carrier.ray x 7) p (r ^^ (u ^^ v))

variable {Y : Bool → Row} {o d : Int} {t m : Nat} {u v : Bool} {f : Op}

theorem computes (q : Dual Y o d t u v u v (Menu.program f) m) :
    Evaluates Y o d t m u v f := by
  intro i j
  have a := tandemAt q (Menu.selected f u v) i j
  rw [←Bool.xor_assoc] at a
  obtain ⟨b,c,_⟩ := rawPair a
  have k := a.2.2.1
  have z := a.2.2.2
  have g (w : Bool) : ((w ^^ (u && v)) ^^ (u || v))=(w ^^ (u ^^ v)) := by
    cases u <;> cases v <;> cases w <;> rfl
  rw [Bool.xor_assoc (EpochFork.value (!i) j ^^ f u v),Bool.xor_self,Bool.xor_false] at k
  rw [g] at z
  exact ⟨a,b,c,k,z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
