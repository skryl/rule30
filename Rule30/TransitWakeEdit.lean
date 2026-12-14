import Rule30.TransitWakePulse
import Rule30.Front

/-!
Once the guard has settled, either value can be installed in the
protected raw cell with the entire row farther right arbitrary.
A single changed cell is a causal diagnostic. Its discrepancy persists
forever at both fronts of the future light cone.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Center (Edge)

def edit (x : Row) (j : Int) : Row := fun k => if k=j then !x k else x k

variable {x y : Row} {a j : Int} {p t i : Nat}

theorem Rail.delta (h : Rail x p j) (e : Agree (j-1) y x) (t : Nat) :
    (ray y t j ^^ ray x t j)=(y j ^^ x j) := by
  induction t with
  | zero => rw [start,start]
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,e.after _ _ (show j-2≤j-1 by omega),
      e.after _ _ (show j-1≤j-1 by omega),h.guard,← ih]
    exact (show ∀ a b c : Bool,
      (localRule c false a ^^ localRule c false b)=(a ^^ b) by decide) _ _ _

theorem Rail.load (h : Rail x p j) (e : Agree (j-1) y x) : Rail y p j := by
  refine ⟨⟨fun k l => (e.after _ k l).trans ((h.before k l).trans (e k l).symm),?_⟩,
    fun t => (e.after _ _ (Int.le_refl _)).trans (h.guard t)⟩
  have q := h.delta e p
  intro u
  rw [u,Bool.xor_right_inj] at q
  exact h.mismatch q

theorem edit.before (x : Row) (j : Int) : Agree (j-1) (edit x j) x :=
  fun k l => if_neg (by omega)

theorem edit.front (x : Row) (j : Int) : Rightmost (edit x j) x j :=
  ⟨by simp [edit],fun _ _ => if_neg (by omega)⟩

theorem Rail.edited (h : Rail x p j) (t : Nat) :
    ray (edit x j) t j= !ray x t j := by
  have q := h.delta (edit.before x j) t
  rw [show edit x j j= !x j from if_pos rfl] at q
  exact (show ∀ a b c : Bool, (a ^^ b)=(!c ^^ c) → a= !b by decide) _ _ _ q

theorem Rail.cone (h : Rail x p j) (t : Nat) :
    run (edit x j) t (j-t)≠run x t (j-t) ∧
      Rightmost (run (edit x j) t) (run x t) (j+t) ∧
      (∀ k, k<j-t → run (edit x j) t k=run x t k) := by
  refine ⟨?_,(edit.front x j).after t,fun k l => ?_⟩
  · change ray (edit x j) t j≠ray x t j
    rw [h.edited];simp
  have z := (edit.before x j).after t (k+t) (by omega)
  rwa [ray,ray,Int.add_sub_cancel] at z

theorem Armed.edit (h : Armed x p j) : Armed (Wake.edit x j) p j :=
  ⟨h.load (Wake.edit.before x j),
    (Wake.edit.front x j).2 (j+1) (by omega) |>.trans h.high⟩

theorem Armed.output (h : Armed x p j) (t : Nat) :
    ray (Wake.edit x j) (t+1) (j+2)= !ray x (t+1) (j+2) := by
  rw [h.copy t,h.edit.copy t,h.edited t]

theorem Rail.above (h : Rail x p j) (e : Edge x a) : a<j := by
  rcases Int.lt_trichotomy j a with l|l|l
  · exact False.elim (h.mismatch (((edge e p).2 _ l).trans (e.2 _ l).symm))
  · subst j;exact False.elim (h.mismatch ((edge e p).1.trans e.1.symm))
  exact l

/-- At every later time the edited seed has this same protected
address. All lower addresses retain their original calibration. -/
theorem calibrated (e : Edge x a) (le : cost (2^i)≤t) (y : Row)
    (g : Agree (tap x a i-1) y (ray x t)) :
    Edge y a ∧ ∀ k, k≤i → tap y a k=tap x a k ∧
      (k<i → ∀ n, raw y a n k=raw x a (t+n) k) := by
  have r := ready_after e le
  have low := r.above (edge e t)
  have f : Edge y a := ⟨(g _ (by omega)).trans (edge e t).1,
    fun u l => (g _ (by omega)).trans ((edge e t).2 u l)⟩
  refine ⟨f,fun k l => ?_⟩
  have lt (m : Nat) (u : k≤m) : tap x a k≤tap x a m := by
    induction u with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans ih (Int.le_of_lt (tap.next e _))
  have z := lt i l
  have a₀ := (ready_after e (Nat.le_trans (cost.mono l) le)).load
    (y:=y) (fun j b => g _ (by omega))
  have eq : tap y a k=tap x a k := by
    apply Eq.symm
    apply at_tap f (t:=0)
    rw [start]
    exact a₀
  refine ⟨eq,fun s n => ?_⟩
  have v := Int.lt_of_le_of_lt (lt (i-1) (by omega))
    (show tap x a (i-1)<tap x a i by
      simpa only [Nat.sub_add_cancel (by omega : 1≤i)] using tap.next e (i-1))
  rw [raw,raw,eq,Carrier.add]
  exact g.after _ _ (by omega)

end Rule30.Transit.Wake
