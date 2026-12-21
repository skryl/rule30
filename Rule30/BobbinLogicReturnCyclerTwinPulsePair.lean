import Rule30.BobbinLogicReturnCyclerTwinPulseFirst
import Rule30.BobbinLogicReturnCyclerTwinMass

/-! Active rows force the next displacement and sometimes a second
active row, which must then be followed by a pause. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
set_option Elab.async false

theorem pair {t : Nat} (a : delta (profile t).labels≠0) :
    (profile (t+1)).order=(profile t).order+1 ∧
    delta (profile (t+1)).labels=phase (send 0 (profile t).labels).ones.length ∧
    Affine.totalOf Affine.mass (profile (t+1)).labels=0 := by
  simp only [profile,nextRow,stepSize,if_neg a]
  refine ⟨trivial,?_,Affine.balanced ..⟩
  have h : (send 0 (profile t).labels).ones.length=Energy.mass (profile t).labels :=
    Energy.mass.length _ _
  rw [h,delta,Duo.Cut.delta,Affine.turnsFive,(Affine.sumFive ..).2,←Duo.Cut.delta]
  unfold delta at a
  rw [if_neg a]
  exact Fin.ext (Duo.Cut.modMass _)

theorem skip {t : Nat} (a : delta (profile t).labels≠0)
    (b : delta (profile (t+1)).labels≠0) : delta (profile (t+2)).labels=0 := by
  change delta (nextRow (profile (t+1))).labels=0
  simp only [nextRow,stepSize,if_neg b]
  rw [delta,Duo.Cut.delta]
  exact Affine.neutral _ _ (pair a).2.2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
