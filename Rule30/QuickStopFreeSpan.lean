import Rule30.QuickStopFreeLeadSharp
import Rule30.QuickStopFreeCode

/-! Time translation at any failed trial preserves the exact first successful operand. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

def Fast (x : Row) (k : Nat) :=
  Primed x ∧ First (issued x) k ∧ choice x k=2

def radius (k : Nat) := 11*k+5
def due (k : Nat) := 11*k+32
def Prefix (x y : Row) (n : Nat) := ∀j : Int,j<21+↑n → x j=y j

theorem speedy (h : Primed x) (g : First (issued x) k) (l : 0<k) :
    Fast x k := by
  have d := (Map.later h g.2 l).2
  have a := launch g
  exact ⟨h,g,by split at d <;> omega⟩

theorem Fast.loss (h : Fast x k) : Map.Loss x (due k) := by
  apply Map.loss h.1 h.2.1
  unfold arrival due
  rw [h.2.2]
  omega

theorem moveChoice (x : Row) (n m : Nat) :
    choice (run x (11*n)) m=choice x (n+m) := by
  rw [choice,choice,Nat.mul_add,run_add]

theorem Fast.advance (h : Fast x k) (l : n≤k) :
    Fast (run x (11*(k-n))) n := by
  refine ⟨h.1.visit (fun j u => h.2.1.2 _ (by omega)),⟨?_,?_⟩,?_⟩
  · rw [issued,moveChoice,Nat.sub_add_cancel l,h.2.2];decide
  · intro j u
    rw [issued,moveChoice]
    exact h.2.1.2 _ (by omega)
  rw [moveChoice,Nat.sub_add_cancel l,h.2.2]

theorem Fast.warning (h : Fast x k) : First (Lead.signal x) (radius k) := by
  have d : Lead.date x k=radius k := by rw [Lead.date,h.2.2];rfl
  rw [←d]
  exact (Lead.word h.1 h.2.1).1

theorem recover (a : Primed x) (b : First (Lead.signal x) (radius k)) :
    Fast x k := by
  obtain ⟨j,h,e⟩ := (Lead.first a).mp b
  have q := Lead.timing a h
  unfold radius at e
  have i : j=k := by omega
  subst j
  exact ⟨a,h,by omega⟩

theorem Prefix.warning (p : Prefix x y n) (l : t≤n) :
    Lead.signal x t=Lead.signal y t := by
  have eq (j : Nat) (u : j≤n) : run x j 20=run y j 20 := by
    apply light_cone
    intro i _ hi
    exact p i (by omega)
  rw [Lead.signal,Lead.signal,eq _ (by omega : t-4≤n),eq _ l,
    eq _ (by omega : t-3≤n),eq _ (by omega : t-2≤n),eq _ (by omega : t-1≤n)]

theorem Fast.retain (h : Fast x k) (a : Primed y) (p : Prefix x y n)
    (l : radius k≤n) : Fast y k := by
  apply recover a
  refine ⟨(p.warning l).symm.trans h.warning.1,?_⟩
  intro j u
  exact (p.warning (by omega : j≤n)).symm.trans (h.warning.2 j u)

end Rule30.Quick.Stop.Free.Port.Span
