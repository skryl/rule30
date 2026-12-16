import Rule30.CouplerEcho
import Rule30.QueueVetoGeneratedResult

/-! The unshifted generated read admits the 37-tick test at zero. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal (lower)
open QueueVeto.Contact QueueVeto.Generated

theorem align {x : Row} {T e : Nat}
    (l : ∀i> -↑e, x i=false)
    (h : ∀i>(31:Int)-↑T+↑e, run x e i=anchor i) : Approach x T := by
  have f : ∀ t : Nat, ∀ i> -(↑e:Int)+↑t, run x t i=false := by
    intro t
    induction t with
    | zero => simpa [run] using l
    | succ t ih =>
      intro i hi
      rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  apply approach (e:=e) (p:=1) (fun i u => f _ _ (by omega))
  intro u g q
  have d : run x u 0=run anchor (u-e) 0 := by
    conv => lhs; rw [show u=e+(u-e) by omega,run_add]
    exact light_cone fun i r _ => h i (by omega)
  rw [d]
  exact (rhythm (lower 0 1 0) (u-e) (fun i _ => by simpa using calm 0 i)).current

namespace Generated

variable (k : Nat) (b : Bool)

theorem early : Approach (QueueVeto.Generated.start k b) (date k) := by
  apply align (e:=entry k)
  · intro i l
    exact support k b i (by unfold roof;omega)
  intro i l
  exact atEntry k b i (by rw [position,ray];omega)

theorem signal :
    Onset (twice (QueueVeto.Generated.start k false)) (date k+106) ∧
    Onset (literal (QueueVeto.Generated.start k false)) (date k+106) := by
  obtain ⟨l,p⟩ := (QueueVeto.Generated.panel k false).fire (polarity k false)
  rw [show date k+106=date k+72+34 by omega]
  exact Echo.first (early k false) l p (by decide) (by decide) fun i h =>
    launched _ _ _ _ (by omega)

theorem quiet (t : Nat) :
    ¬twice (QueueVeto.Generated.start k true) t ∧
    ¬literal (QueueVeto.Generated.start k true) t := by
  apply never (early k true) (p:=4) _ _ t
  · rw [idle,restored];exact (QueueVeto.Generated.panel k true).1
  rw [idle,restored]
  exact ((QueueVeto.Generated.panel k true).block (polarity k true)).1

theorem exactSignal (n : Nat) :
    let x := encoding.row (input b n)
    let h := Halts CTS.next CTS.halted (QueueVeto.Generated.first (input b n))
    ((∃ t, twice x t) ↔ h) ∧ ((∃ t, literal x t) ↔ h) := by
  dsimp only
  rw [correct,installed,response]
  cases b
  · have h := signal (count n)
    exact ⟨iff_of_true ⟨_,h.1.1⟩ rfl,iff_of_true ⟨_,h.2.1⟩ rfl⟩
  exact ⟨iff_of_false (fun ⟨t,h⟩ => (quiet _ t).1 h) (by decide),
    iff_of_false (fun ⟨t,h⟩ => (quiet _ t).2 h) (by decide)⟩

end Generated
end Rule30.Coupler.Echo
