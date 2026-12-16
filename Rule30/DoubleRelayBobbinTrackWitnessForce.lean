import Rule30.DoubleRelayBobbinTrackWitnessHistory

/-! An altered stationary reading at any first aperture suppresses all later reports at their original dates. No assumptions are needed on any other observation in the competing record. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

open Retry.Sparse (cursor tick)

variable {p : CTS.Program} {g i n t : Nat} {w : Word} {C D : Column}
local notation "F" => column (field p g w)

private theorem nonempty (h : Retry.tape p w n≠[]) : ∀j<n,Retry.tape p w j≠[] := by
  induction n with
  | zero => intro j l;omega
  | succ n ih =>
    have u : Retry.tape p w n≠[] := by
      intro z
      apply h
      rw [Retry.tape,iter_next,CTS.next]
      unfold Retry.tape at z
      rw [z]
      exact z
    intro j l
    rcases Nat.lt_or_eq_of_le (show j≤n by omega) with a|rfl
    · exact ih u j a
    exact u

theorem fields (r : ring p g C t=true) :
    passes p g C (guess p t)=true ∧
    (cursor p g (guess p t).length C (rank p t)).nominal=t := by
  simp only [ring,test,Bool.and_eq_true,decide_eq_true_eq] at r
  exact ⟨r.1.2,r.2.2⟩

theorem force (q : p.size=8) (a : ring p g F t=true)
    (b : ring p g D t=true) (l : i<rank p t) :
    Retry.Sparse.read p g w.length D i=(Retry.tape p w i).head? ∧
    D (tick p g (3*i+1))=F (tick p g (3*i+1)) := by
  obtain ⟨_,_,z,j,h⟩ := (on_field q).mp a
  have d : j=rank p t := (Locator.at_rank q h).symm
  subst j
  have e := (fields a).2.trans (fields b).2.symm
  rw [z] at e
  have o : Contact.Open p.size (Queue.data p).length ((Queue.code p).row w) (rank p t) t :=
    by rw [q];exact h.2.1
  have c : Retry.tape p w (rank p t)≠[] := by
    rw [Retry.tape,(o.inspect _).mp h.2.2]
    decide
  have r (k : Nat) (u : k<rank p t) :
      3*k+3≤(cursor p g w.length F k).edge := by
    have d : cursor p g w.length F k=
        ⟨Retry.elapsed p w k,Queue.limit (3*k) (Retry.tape p w k)⟩ :=
      Retry.Sparse.cursor_at p g w k
    have y := List.length_pos_iff.mpr (nonempty c k u)
    rw [d]
    simp only [Queue.limit]
    omega
  obtain ⟨u,v⟩ := aperture e r l
  exact ⟨u.symm.trans (Retry.Sparse.read_correct p w g i),v.symm⟩

theorem suppress (q : p.size=8) (a : ring p g F t=true)
    (b : D (tick p g (3*i+1))≠F (tick p g (3*i+1))) (l : i<rank p t) :
    ring p g D t=false :=
  Bool.eq_false_iff.mpr (fun h => b (force q a h l).2)

theorem earlier (e : ∀k<tick p g (3*i+1),C k=D k) (l : rank p t<i) :
    ring p g C t=ring p g D t := by
  apply only
  apply window
  intro k z
  apply e
  apply Nat.lt_of_le_of_lt z
  unfold last tick
  exact Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _

end Rule30.DoubleRelay.Bobbin.Track.Witness
