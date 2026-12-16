import Rule30.QuickLibrarySteerPicketCutoffDecision

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
open Vault Rim Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! The same cutoff applies to the first deviation from the
heartbeat, and to any family sharing one fixed departure from stock
even when no eastern periodicity is assumed. -/

variable {x : Row} {n w p : Nat}

theorem disturbed (h : Head x) :
    (∃t,run x t 0≠beat t) ↔ ∃t,alarm x t := by
  constructor
  · rintro ⟨t,d⟩
    obtain ⟨m,_,a⟩ := findLow x (t+1) (fun q => d (h.beats q t (by omega)))
    exact ⟨_,(h.first a).1⟩
  rintro ⟨t,d⟩
  obtain ⟨m,a,_⟩ := trip_of_alarm h d
  refine ⟨4*m+2,?_⟩
  have q : beat (4*m+2)=false := by
    rw [beat,show (4*m+2)%4=2 by omega];rfl
  rw [q,(h.first a).1.2.2]
  decide

theorem heartbeat (d : Description) :
    d.reports=true ↔ ∃t,run d.row t 0≠beat t :=
  d.exact.trans (disturbed d.head).symm

theorem fixed (h : Head x) (e : ∃j<(w:Int),x j≠stock j) :
    scan x (horizon (levels w))=true ↔ ∃t,alarm x t := by
  rw [scan_exact]
  constructor
  · rintro ⟨n,l,q⟩
    obtain ⟨m,_,a⟩ := findLow x (horizon (levels w))
      (fun d => Bool.noConfusion ((d n l).symm.trans q))
    exact ⟨_,(h.first a).1⟩
  rintro ⟨t,d⟩
  obtain ⟨m,a,_⟩ := trip_of_alarm h d
  exact ⟨m,observed h a e,a.2⟩

theorem stable (h : Head x) (e : ∃j<(w:Int),x j≠stock j)
    {y : Row} (a : ∀i<(w:Int)+4*↑(horizon (levels w))+3,x i=y i) :
    (∃t,alarm x t) ↔ ∃t,alarm y t := by
  have g : Head y := by intro j l;rw [←a _ (by omega),h _ l]
  have f : ∃j<(w:Int),y j≠stock j := by
    obtain ⟨j,l,b⟩ := e
    exact ⟨j,l,by rw [←a _ (by omega)];exact b⟩
  rw [←fixed h e,←fixed g f,scan_exact,scan_exact]
  constructor
  · rintro ⟨m,l,b⟩
    exact ⟨m,l,by rw [←Vault.agree a _ _ (by omega),b]⟩
  rintro ⟨m,l,b⟩
  exact ⟨m,l,by rw [Vault.agree a _ _ (by omega),b]⟩

theorem East.run (e : East x w p) (t : Nat) : East (Rule30.run x t) (w+t) p := by
  induction t with
  | zero => exact e
  | succ t ih =>
    refine ⟨e.1,?_⟩
    intro i l
    rw [Rule30.run,Rule30.step,Rule30.step,show i+p-1=i-1+p by omega,
      show i+p+1=i+1+p by omega,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]

theorem after_setup (e : East x w p) (t : Nat) (h : Head (run x t)) :
    scan (run x t) (deadline (w+t) p)=true ↔ ∃n,alarm x (t+n) := by
  rw [scanner h (e.run t)]
  simp only [alarm,run_add,Nat.add_assoc]

end Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
