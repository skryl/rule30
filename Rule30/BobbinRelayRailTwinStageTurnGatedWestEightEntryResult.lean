import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryMarker

/-!
Ordinary WestEight selects either the sum or the carry and renews its gate forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def choose (u v z : Bool) := if z then (u ^^ v) else (u && v)

theorem checkAdder : ∀u v z : Bool,
    let w := arithmetic u v z
    w.testBit 0=((u && v) ^^ z) ∧ w.testBit 1=(u ^^ v) ∧ w.testBit 4= !v ∧
    gate w=choose u v z := by
  decide +kernel

theorem half (n : Nat) (b : 0<n) (u v z : Bool) (p e : Nat → Bool) :
    let y := Rule30.run (row n u v z p e) (8*n)
    y (-↑n)=((u && v) ^^ z) ∧ y (-↑n+1)=(u ^^ v) ∧ y (-↑n+4)= !v := by
  have g := (entry n b u v z p e).2
  have q := checkAdder u v z
  dsimp only at q
  rw [←g,takeWord _ _ _ _ (by decide),takeWord _ _ _ _ (by decide),
    takeWord _ _ _ _ (by decide),show -(↑n:Int)+↑(0:Nat)= -↑n by omega] at q
  exact ⟨q.1,q.2.1,q.2.2.1⟩

theorem select (n : Nat) (b : 0<n) (u v z : Bool) (e : Nat → Bool) :
    let x := row n u v z west e
    mark x n=true ∧ (∀j<n,mark x j=false) ∧
    Rule30.run x (8*n+8) (-↑n-1)=choose u v z ∧
    ∀k : Nat,Wall (Rule30.run x (8*n+8*k)) (-↑n-↑k) := by
  have a := first n b u v z west e 5 finish
  have g := entry n b u v z west e
  refine ⟨a.1,a.2,?_,?_⟩
  · dsimp only
    rw [Rule30.run_add,(near g.1).1,g.2]
    exact (checkAdder _ _ _).2.2.2
  intro k
  rw [Rule30.run_add]
  exact repeats g.1 k

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
