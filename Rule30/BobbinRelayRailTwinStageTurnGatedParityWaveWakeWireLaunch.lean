import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireReach

/-!
Specialization to the two-register arithmetic launch. The independent one-cell contrast does not disturb either eastern count diagnostic.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Varying a western input bit leaves every sample of the eastern
arithmetic diagnostic unchanged, even outside the prescribed dates. -/
theorem eastRead (x : Row) (a : Int) (l : a≤ -908) (t : Nat) :
    Reread.observeAt (flipAt x a) t=Reread.observeAt x t := by
  have h : East (flipAt x a) x 0 0 (-908) := by
    intro j v
    rw [rail,rail,Rule30.run,Rule30.run]
    exact (oneCell x _).2 _ (by omega)
  have g := follow h t (rise (-908) t+1) (by omega)
  rw [Nat.zero_add,rail,rail,
      show 0-(t : Int)+(rise (-908) t+1)=↑t-907 by unfold rise;omega] at g
  exact g

theorem before (x : Row) (N i t : Nat) (u : release N+i≤t) (r : Nat) :
    Reread.observeAt (flipAt x (point (origin N) t i)) r=Reread.observeAt x r := by
  apply eastRead
  unfold point origin
  omega

theorem active (N j : Nat) (v : j≤N) (l : j≠0) (c : Bool) :
    let x := launch N 1 j c []
    let o := origin N
    let T := release N
    ∃i,∀r,∃n,i<n ∧ r<hop x o T i n ∧
      ∀t≥since x o T (n+1)+address x o T n,∃s<4,∀b,Bridge x o T i n (t+s) b := by
  intro x o T
  exact fixedSource (x:=x) (o:=o) (T:=T) (drivenBit v l c)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
