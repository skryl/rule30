import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryRegister

/-!
The chosen western program runs on the captured word and can then return to ordinary feedback. A fixed choice of the western operand passes the distant bit through.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def compiled (n : Nat) (u v z : Bool) (cs : List Op) (w : Nat) :=
  row n u v z (profile cs) w.testBit

theorem install (n : Nat) (b : 0<n) (u v z : Bool) (cs : List Op) (w : Nat) :
    let x := compiled n u v z cs w
    Same x (band 0) (-6-545*(↑n+↑cs.length)) ∧
    (∀i : Int,7*↑n+6+↑w≤i → x i=false) ∧
    mark x n=true ∧ (∀j<n,mark x j=false) ∧
    Ready (Rule30.run x (8*n)) (-↑n) cs ∧
    East (Rule30.run x (8*n)) (-↑n) (stored n u v z w) := by
  have g := first n b u v z (profile cs) w.testBit (tag cs) (fitted cs)
  exact ⟨patch n b u v z cs _,blank _ _ _ _ _ _,
    g.1,g.2,(entry n b u v z _ _).1,captured _ _ _ _ _ _⟩

theorem commands (n : Nat) (b : 0<n) (u v z : Bool) (cs ds : List Op) (w : Nat) :
    let x := compiled n u v z (cs++ds) w
    let y := Rule30.run x (8*n+8*cs.length)
    Ready y (-↑n-↑cs.length) ds ∧
    East y (-↑n-↑cs.length) (compute cs (stored n u v z w)) := by
  have g := install n b u v z (cs++ds) w
  dsimp only
  rw [Rule30.run_add]
  exact prefixRun cs g.2.2.2.2.1 g.2.2.2.2.2

theorem forever (n : Nat) (b : 0<n) (u v z : Bool) (cs : List Op) (w k : Nat) :
    let x := compiled n u v z cs w
    Holds (Rule30.run x (8*n+8*cs.length+8*k)) (-↑n-↑cs.length-↑k)
      (history (compute cs (stored n u v z w)) k) := by
  have g := commands n b u v z cs [] w
  dsimp only at g ⊢
  rw [List.append_nil] at g
  rw [Rule30.run_add]
  exact orbit ⟨g.1,g.2⟩ k

theorem compare (n : Nat) (b : 0<n) (v z : Bool) (w : Nat) :
    Rule30.run (compiled n (!z) v z [] w) (8*n+8) (-↑n-1)=v := by
  have g := (select n b (!z) v z w.testBit).2.2.1
  refine g.trans ?_
  cases v <;> cases z <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
