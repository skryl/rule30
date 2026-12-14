import Rule30.TransitWakeBound

/-!
If the first difference after a delay survives one full period,
the preceding ray must remain zero. It is then impossible to erase
the difference. Otherwise the agreeing prefix extends by at least
one cell after that period.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Center (Edge)

def Closed (x : Row) (p : Nat) (j : Int) :=
  Agree j (ray x p) x

structure Change (x : Row) (p : Nat) (j : Int) : Prop where
  before : Closed x p (j-1)
  mismatch : ray x p j≠x j

structure Rail (x : Row) (p : Nat) (j : Int) : Prop extends Change x p j where
  guard : ∀ t, ray x t (j-1)=false

variable {x : Row} {a j : Int} {p n : Nat}

theorem Closed.after (h : Closed x p j) (t : Nat) : Closed (ray x t) p j := by
  unfold Closed
  rw [← Carrier.add,Nat.add_comm,Carrier.add]
  exact Carrier.Agree.after h t

theorem Closed.repeat (h : Closed x p j) (t : Nat) (k : Int) (l : k≤j) :
    ray x (t+p) k=ray x t k := by
  rw [Carrier.add]
  exact h.after t k l

theorem Closed.lower (h : Closed x p j) {k : Int} (l : k≤j) : Closed x p k :=
  fun _ u => h _ (Int.le_trans u l)

theorem Closed.again (h : Closed x p (j-1)) (e : ray x p j=x j) : Closed x p j := by
  intro k l
  by_cases a : k=j
  · rwa [a]
  exact h k (by omega)

theorem Closed.multiple (h : Closed x p j) (n : Nat) : Closed x (p*n) j := by
  induction n with
  | zero => intro k _;rw [Nat.mul_zero,start]
  | succ n ih =>
    intro k l
    rw [Nat.mul_succ,h.repeat _ _ l,ih _ l]

theorem reset (h : Closed x p (j-1)) (u : ray x n (j-1)=true) :
    Closed (ray x (n+1)) p j := by
  apply (h.after _).again
  rw [← Carrier.add,show n+1+p=n+p+1 by omega,Carrier.advance,Carrier.advance,
    h.repeat _ _ (by omega),h.repeat _ _ (by omega),u]
  simp [localRule]

theorem resolve (h : Closed x p (j-1)) (pos : 0<p)
    (e : ¬Closed (ray x p) p j) : Rail x p j := by
  have n : ray x p j≠x j := fun q => e ((h.again q).after p)
  have low (t : Nat) (lt : t<p) : ray x t (j-1)=false := by
    cases v : ray x t (j-1)
    · rfl
    have a := (reset h v).after (p-(t+1))
    rw [← Carrier.add,Nat.add_sub_cancel' (by omega)] at a
    exact False.elim (e a)
  refine ⟨⟨h,n⟩,fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<p
    · exact low _ l
    have v := h.repeat (t-p) (j-1) (Int.le_refl _)
    rw [Nat.sub_add_cancel (by omega)] at v
    exact v.trans (ih _ (by omega))

theorem Rail.flip (h : Rail x p j) (t : Nat) : ray x (t+p) j= !ray x t j := by
  induction t with
  | zero =>
    rw [Nat.zero_add,start]
    exact (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ h.mismatch
  | succ t ih =>
    rw [show t+1+p=t+p+1 by omega,Carrier.advance,Carrier.advance,h.guard,h.guard,
      h.before.repeat _ _ (by omega),ih]
    simp [localRule]

theorem Rail.later (h : Rail x p j) (t : Nat) : Rail (ray x t) p j := by
  refine ⟨⟨h.before.after t,?_⟩,fun s => ?_⟩
  · rw [← Carrier.add,h.flip]
    simp
  rw [← Carrier.add,h.guard]

theorem Rail.double (h : Rail x p j) : Closed x (p*2) j := by
  apply (h.before.multiple 2).again
  rw [Nat.mul_two,h.flip]
  have v := h.flip 0
  rw [Nat.zero_add,start] at v
  simp [v]

theorem Rail.unique {k : Int} (h : Rail x p j) (g : Rail x p k) : j=k := by
  rcases Int.lt_trichotomy j k with l|l|l
  · exact False.elim (h.mismatch (g.before _ (by omega)))
  · exact l
  exact False.elim (g.mismatch (h.before _ (by omega)))

end Rule30.Transit.Wake
