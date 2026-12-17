import Rule30.TrackQuorumBankLive

/-! At physical date t, no sample dated later than t can matter.
The equality applies to arbitrary bit streams, including streams
which never arose from a valid input. -/
namespace Rule30.TrackQuorum.Bank
open TrackLyric.West
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : CTS.Program} {f g : Stream} {s n t : Nat}

theorem restored (p : CTS.Program) (h : ∀u,u≤t → f u=g u) :
    restore p f t=restore p g t :=
  Prod.ext (h t (Nat.le_refl _)) (back p (fun u l => h u (by omega)))

theorem stored (p : CTS.Program) (h : ∀u,u≤t → f u=g u) :
    Probe.record (restore p f) t=Probe.record (restore p g) t := by
  induction t with
  | zero => rw [Probe.record,Probe.record,restored p h]
  | succ t ih =>
    rw [Probe.record,Probe.record,restored p h,ih (fun i l => h i (by omega))]

theorem opened (p : CTS.Program) (h : ∀u,u≤s → f u=g u) :
    beginAt p f s=beginAt p g s := by
  rw [beginAt,beginAt,previous p still (show ∀u,u<s+1 → f u=g u from
    fun i l => h i (by omega)),Probe.beginAt,Probe.beginAt,Probe.prepare,Probe.prepare,stored p h]

theorem updated (p : CTS.Program) (h : ∀u,u≤s+n → f u=g u) :
    iterate p f s n=iterate p g s n := by
  induction n with
  | zero => exact opened p h
  | succ n ih =>
    rw [iterate,iterate,h _ (by omega),ih (fun i l => h i (by omega))]

theorem forward (h : ∀u,u≤t → f u=g u) (a : alarm p f t) : alarm p g t := by
  obtain ⟨k,n,d,rfl,z⟩ := (reading ..).mp a
  have r : Probe.found p (restore p g) k :=
    (Probe.causal (f:=restore p f) (g:=restore p g) (p:=p) (k:=k)
      (fun i l => h i (by have := Probe.timely p k;omega))).mp d
  exact (reading ..).mpr ⟨k,n,r,rfl,by rw [←updated p h];exact z⟩

theorem causal (p : CTS.Program) (h : ∀u,u≤t → f u=g u) :
    alarm p f t ↔ alarm p g t := ⟨forward h,forward fun i l => (h i l).symm⟩

end Rule30.TrackQuorum.Bank
