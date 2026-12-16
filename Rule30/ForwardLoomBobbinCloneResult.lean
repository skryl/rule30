import Rule30.ForwardLoomBobbinCloneTests
import Rule30.ForwardLoomBobbinCloneSound

/-! Under any fixed history of at most four sweeps, a nonempty
phase-preserving word cannot regenerate two or more exact copies
of itself. Entirely unrestricted internal cursor motion is allowed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
open Action (act below rep)
set_option Elab.async false

variable {s w y : Tape}

theorem crossing (l : s.length≤4) (e : below w s=w++y) :
    Ready (gen (act w s,y) 58) := surplus profiles l e

/-- An integral multiplier would hit a whole-copy boundary arbitrarily
late. From any such boundary, consuming one copy adds at least two. -/
theorem boundaries (a : act w s=s) (hne : w≠[]) {k : Nat}
    (h : below w s=rep w (k+2)) (n : Nat) :
    ∃ j≥n, ∃ d, run (s,rep w (k+1)) j=(s,rep w (d+1)) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,k,rfl⟩
  | succ n ih =>
    obtain ⟨j,q,d,e⟩ := ih
    have b : 0<w.length := by cases w <;> simp_all
    refine ⟨j+w.length,by omega,d+(k+1),?_⟩
    rw [run_add,e,rep,eaten,a,h,←rep.add]
    rfl

/-- Exact replication is impossible, even with arbitrary shifts
inside the block and no bound on its size. -/
theorem multiple (l : s.length≤4) (a : act w s=s) (hne : w≠[]) (k : Nat) :
    below w s≠rep w (k+2) := by
  intro h
  have r := crossing (w:=w) (s:=s) (y:=rep w (k+1)) l (by rw [h,rep])
  rw [a] at r
  obtain ⟨t,g⟩ := reaches r
  obtain ⟨j,e,d,f⟩ := boundaries a hne h t
  have z := g.persists (j-t)
  rw [←run_add,Nat.add_sub_of_le e,f] at z
  obtain ⟨m,c,H⟩ := z
  change enabled m (rep w (d+1))=true at H
  rw [rep,enabled,List.all_append,Bool.and_eq_true] at H
  have u : Ready (s,w) := ⟨m,c,H.1⟩
  exact u.blocks hne k h

theorem double (l : s.length≤4) (a : act w s=s) (hne : w≠[]) :
    below w s≠w++w := by
  simpa [rep] using multiple l a hne 0

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
