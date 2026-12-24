import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryLaunch

/-!
The first high on two fixed offsets marks the collision for every controller mode. No date or distance is queried.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A fixed pair of sites in the frame moving west once in eight ticks. -/
def mark (x : Row) (j : Nat) :=
  Rule30.run x (8*j) (-↑j-1) || Rule30.run x (8*j) (-↑j-3)

theorem silent (n : Nat) (u v z : Bool) (p e : Nat → Bool) (j : Nat) (l : j<n) :
    mark (row n u v z p e) j=false := by
  have h := (loaded n u v z p e).2
  have a := empty h (8*j) (9*(n-j)-1) (by omega) (by omega)
  have b := empty h (8*j) (9*(n-j)-3) (by omega) (by omega)
  rw [show start n+↑(8*j:Nat)+↑(9*(n-j)-1:Nat)= -↑j-1 by unfold start;omega] at a
  rw [show start n+↑(8*j:Nat)+↑(9*(n-j)-3:Nat)= -↑j-3 by unfold start;omega] at b
  rw [mark,a,b,Bool.false_or]

theorem stamp : ∀s : Fin 6,(state s).testBit 7 || (state s).testBit 5 := by
  decide +kernel

theorem first (n : Nat) (b : 0<n) (u v z : Bool) (p e : Nat → Bool)
    (s : Fin 6) (f : Fits p s) :
    mark (row n u v z p e) n=true ∧ ∀j<n,mark (row n u v z p e) j=false := by
  refine ⟨?_,silent n u v z p e⟩
  have h := (entry n b u v z p e).1
  have a := h 0
  have q := h 2
  rw [show -(↑n:Int)-1-↑(0:Nat)= -↑n-1 by omega,f _ (by decide)] at a
  rw [show -(↑n:Int)-1-↑(2:Nat)= -↑n-3 by omega,f _ (by decide)] at q
  rw [mark,a,q]
  exact stamp s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
