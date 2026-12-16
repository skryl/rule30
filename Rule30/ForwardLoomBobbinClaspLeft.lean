import Rule30.ForwardLoomBobbinClaspCheck

/-! Resolving an unmatched left suffix can reach the start of the
word before the suffix empties. At that precise point the entry
phases must be the Spool pulse. The remaining debt is the complete
left fringe, so its cursor is known. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clasp
open Action (act below)
open Spool (pulse)
set_option Elab.async false

theorem west_eq (s b t : Tape) :
    (west (act t s) b t).2=(s,below t s) := by
  induction t generalizing s b with
  | nil => rw [Action.none,Clone.empty];rfl
  | cons r w ih =>
    change (west (act ([r]++w) s) b (r::w)).2=(s,below ([r]++w) s)
    rw [Action.append,below.product,west]
    simp only [ih,Seal.back_eq]

theorem west_bound (b d v : Tape) (k : d≠[]) :
    (west (act v pulse) b (d++v)).1≤capacity (below v pulse++(b++d)) := by
  induction d generalizing b with
  | nil => contradiction
  | cons r d ih =>
    by_cases f : d=[]
    · rw [f,List.singleton_append,west]
      simp only [west_eq,beq_self_eq_true,if_true]
      exact Nat.min_le_left _ _
    rw [List.cons_append,west]
    have a := ih (b++[r]) f
    rw [List.append_assoc b,List.singleton_append] at a
    exact Nat.le_trans (Nat.min_le_right _ _) a

/-- Every shorter balanced prefix is available to the backwards
calculation. Its color bounds what it can demand from the fringe. -/
def Earlier (x w : Tape) := ∀z : Tape, z.length≤w.length → below z pulse=x++z →
    tag (act z pulse)≤capacity x

theorem lower_bound (x w t : Tape) (e : x++w=below w pulse++t)
    (b : Earlier x w) (n : Nat) :
    lower n (act w pulse,t)≤capacity x := by
  induction n generalizing w t with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [lower]
    by_cases k : t=[]
    · rw [k,List.append_nil] at e
      simp only [k,beq_self_eq_true,if_true]
      exact b _ (Nat.le_refl _) e.symm
    simp only [beq_iff_eq,k,if_false]
    have peel (z : Tape) (f : w=z++t) (g : below w pulse=x++z) :
        lower n (behind (act w pulse,t)).2≤capacity x := by
      subst w
      have j : z.length≤(z++t).length := by rw [List.length_append];omega
      have d : Earlier x z := fun u l=>b u (Nat.le_trans l j)
      rw [below.product] at g
      rw [Action.append,behind]
      simp only [west_eq]
      exact ih _ _ g.symm d
    rcases List.append_eq_append_iff.mp e with ⟨z,f,g⟩|⟨z,f,g⟩
    · exact Nat.le_trans (Nat.min_le_right _ _) (peel z g f)
    by_cases z0 : z=[]
    · rw [z0,List.append_nil] at f
      rw [z0,List.nil_append] at g
      exact Nat.le_trans (Nat.min_le_right _ _)
        (peel [] (by simpa using g.symm) (by simpa using f.symm))
    have a := west_bound [] z w z0
    rw [List.nil_append,←f] at a
    rw [g]
    exact Nat.le_trans (Nat.min_le_left _ _) a

end Rule30.ForwardLoom.Bobbin.Fifo.Clasp
