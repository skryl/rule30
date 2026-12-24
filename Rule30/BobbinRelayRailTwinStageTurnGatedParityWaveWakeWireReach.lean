import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireRoute

/-!
One fixed generated tap reaches arbitrarily distant higher targets on the same launch. Indeed an unbounded collection of source taps each has this property.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem color (f : Nat → Nat) :
    ∃p<2,∀m,∃i,m<i ∧ f i%2=p := by
  by_cases g : ∀m,∃i,m<i ∧ f i%2=0
  · exact ⟨0,by decide,g⟩
  have b : ∃m,¬∃i,m<i ∧ f i%2=0 := by
    apply Classical.byContradiction
    intro a
    exact g (fun m => Classical.byContradiction (fun e => a ⟨m,e⟩))
  obtain ⟨m,a⟩ := b
  refine ⟨1,by decide,?_⟩
  intro r
  have z : f (m+r+1)%2≠0 := fun e => a ⟨_,by omega,e⟩
  exact ⟨m+r+1,by omega,by omega⟩

variable {x : Row} {o : Int} {T : Nat}

theorem far (h : Drifted x o T) :
    ∃p<2,(∀m,∃i,m<i ∧ address x o T i%2=p) ∧
      ∀i,address x o T i%2=p → ∀r,∃n,i<n ∧ r<hop x o T i n ∧
        ∀t≥since x o T (n+1)+address x o T n, ∃s<4,∀b,Bridge x o T i n (t+s) b := by
  obtain ⟨p,u,w⟩ := color (address x o T)
  refine ⟨p,u,w,?_⟩
  intro i e r
  obtain ⟨n,a,b⟩ := w (address x o T i+2*r+4)
  have m := deep h n
  have f := deep h i
  refine ⟨n,by omega,by unfold hop;omega,?_⟩
  intro t y
  obtain ⟨s,v,z⟩ := routed h y
  exact ⟨s,v,z i (by omega) (e.trans b.symm)⟩

theorem fixedSource (h : Drifted x o T) :
    ∃i,∀r,∃n,i<n ∧ r<hop x o T i n ∧
      ∀t≥since x o T (n+1)+address x o T n,∃s<4,∀b,Bridge x o T i n (t+s) b := by
  obtain ⟨_,_,w,e⟩ := far h
  obtain ⟨i,_,v⟩ := w 0
  exact ⟨i,e i v⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
