import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandRegister

/-!
Every operation and the subsequent infinite ordinary WestEight execution take place on a single orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem before (cs ds : List Op) (w : Nat) :
    let y := Rule30.run (launchWord (cs++ds) w) (8*cs.length)
    Ready y (0-↑cs.length) ds ∧ East y (0-↑cs.length) (compute cs w) :=
  prefixRun cs (ready (cs++ds) (seed w)) (launchData _ _)

theorem operating (cs ds : List Op) (w : Nat) (c : Op) :
    let x := launchWord (cs++c::ds) w
    let k := cs.length
    let z := compute cs w
    word (Rule30.run x (8*k)) (0-↑k) 8=z%256 ∧
    site x 0 (k+1)=call c z ∧
    (word (Rule30.run x (8*k)) (0-↑k) 8).testBit 0=site x 0 k := by
  have e := before cs (c::ds) w
  refine ⟨strip e.2,?_,?_⟩
  · dsimp only
    rw [site,Nat.mul_succ,Rule30.run_add,show (0:Int)-↑(cs.length+1:Nat)=0-↑cs.length-1 by omega,
      pulse e.1,strip e.2,call,call,Nat.mod_mod]
  dsimp only
  rw [takeWord _ _ _ _ (by decide),show (0:Int)-↑cs.length+↑(0:Nat)=0-↑cs.length by omega]
  rfl

theorem terminal (cs : List Op) (w : Nat) :
    Holds (Rule30.run (launchWord cs w) (8*cs.length))
      (0-↑cs.length) (compute cs w) := by
  have e := before cs [] w
  rw [List.append_nil] at e
  exact e

theorem release (cs : List Op) (w k : Nat) :
    let x := launchWord cs w
    let t := cs.length+k
    Holds (Rule30.run x (8*t)) (0-↑t) (history (compute cs w) k) := by
  dsimp only
  rw [Nat.mul_add,Rule30.run_add,show (0:Int)-↑(cs.length+k:Nat)=0-↑cs.length-↑k by omega]
  exact orbit (terminal cs w) k

theorem exactPatch (cs : List Op) (w : Nat) :
    (∀i : Nat,launchWord cs w (↑i)=w.testBit i) ∧
    (∀i≤(-6:Int)-545*↑cs.length,launchWord cs w i=band 0 i) ∧
    ∀k : Nat, Holds (Rule30.run (launchWord cs w) (8*(cs.length+k)))
      (0-↑(cs.length+k:Nat)) (history (compute cs w) k) := by
  refine ⟨?_,?_,release _ _⟩
  · intro i
    rw [←Int.zero_add (↑i:Int),launchData]
  exact bounded cs (ready cs (seed w))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
