import Rule30.DoubleRelayReelStationRefrainSource

/-! One common eventually periodic west suffices for both inputs.
The return after two rounds has the same western half-line as the
return after one, giving an explicit finite closing bound. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open Diagonal.Packets.Spatial
set_option Elab.async false

private theorem same (i n : Nat) : build flow (i+1) n=build flow (i+2) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [build,build,ih (i+1),show flow (i+1)=false by simp [flow],show flow (i+2)=false by simp [flow]]

theorem half (a : Bool) (r : Row) :
    Routing.Op.LeftEq (run (issue a r) (period*2)) (run (issue a r) period) := by
  have e : tape flow 1=tape flow 2 := by
    funext j
    exact congrFun (same 0 _) _
  have v := (initial a r).next.west
  rw [e] at v
  exact ((initial a r).again 2).west.trans v.symm

theorem periodic (a : Bool) (r : Row) :
    Repeats (issue a r) (-1-2*(period:Int)) (2^(2*(period*2))) := by
  apply Determined.repeats
  apply determines (s:=period) (d:=period) (by decide) (by omega)
  intro j l
  have h := half a r (j+↑(period*2:Nat)) (by omega)
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,h]
  rw [show j+↑(period*2:Nat)=j+period+period by omega]

theorem stock :
    ∃s p : Nat,0<p ∧ s+p≤2^(2*(period*2)) ∧
      ∀a r j,j≤ -1-2*(period:Int)-s → issue a r (j-p)=issue a r j := by
  obtain ⟨s,p,d,l,e⟩ := periodic false (fun _ => false)
  refine ⟨s,p,d,l,?_⟩
  intro a r j h
  have z := e j h
  simp only [issue,seed,if_pos (show j<0 by omega),if_pos (show j-(p:Int)<0 by omega)] at z ⊢
  exact z

end Rule30.DoubleRelay.Reel.Station.Refrain
