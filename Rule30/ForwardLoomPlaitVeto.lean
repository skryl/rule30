import Rule30.ForwardLoomPlaitEdit

/-! Veto is all-time, including vertical windows over the edit.
At every positive even depth the fourth left child is editable
at exactly the same tick and site. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly.Home.Nine
open Bobbin (high)

def changed (x : Row) (k t : Nat) :=
  if t<edit k then run x t else run (patch x k) (t-edit k)
def foundEdit (x : Row) (k t : Nat) :=
  ∀u,u<4096 → changed x k (t+u) sensor=beat 0 u

variable {x y : Row} {i k n t : Nat}

theorem Loaded.edited (g : Loaded x i i n) (u : Closed y i i n)
    (h : 0<k) (l : k<n) (q : label i k=false) (t : Nat) :
    changed x k t sensor=run y t sensor := by
  rw [changed]
  split
  · rename_i b
    apply Decidable.byContradiction
    intro z
    obtain ⟨_,m,v,a⟩ := (g.loss u t).mp z
    unfold edit slot period6 at b
    unfold endAt at v
    unfold period6 at a
    omega
  rename_i b
  have r := rebase (k:=slot k) (Ready.after u (slot k)) rfl
  have m := Aligned.trace (g.patch l q).2.1 r (t-edit k)
    (fun j _ => iff_of_false (lost h l q j) ((off i i n).after (slot k) j))
  rwa [←run_add,←show edit k=period6*slot k from rfl,
    Nat.add_sub_of_le (Nat.le_of_not_lt b)] at m

theorem Loaded.veto (g : Loaded x i i n)
    (h : 0<k) (l : k<n) (q : label i k=false) (t : Nat) :
    ¬foundEdit x k t ∧ ¬detector.fires (changed x k t) := by
  constructor
  · intro w
    have u := closed i i n
    apply (silence u (off i i n) t).1
    intro j b
    rw [←g.edited u h l q]
    exact w j b
  rw [changed]
  split
  · rename_i z
    have v : t<Plait.alarm n := by
      unfold edit slot period6 at z
      unfold Plait.alarm endAt period6
      omega
    exact ((g.first (equal i n)).2.2 t v).2
  exact (silence (g.patch l q).2.1 (lost h l q) _).2

theorem fourth (i : Nat) : 3<span (i+2) ∧ label (i+2) 3=false := by
  obtain ⟨w,e⟩ := starts i
  rw [size,label,labels,e]
  exact ⟨by simp,rfl⟩

theorem changedChild {i : Nat} (h : 0<i) :
    let x := board i i
    let k := 3
    let y := run x 3317490
    3317490=edit k ∧ y 7=false ∧ high y 7=true ∧ (∀j,j≠7 → high y j=y j) ∧
    Retry.First x (alarm (span (2*i))) ∧
    ∀t,¬foundEdit x k t ∧ ¬detector.fires (changed x k t) := by
  have u : 3<span (2*i) ∧ label (2*i) 3=false := by
    rw [show 2*i=2*i-2+2 by omega]
    exact fourth _
  have g := installed (2*i) (2*i) (span (2*i))
  have r := g.patch u.1 u.2
  have f : 3317490=edit 3 := by decide
  simp only [f,board]
  exact ⟨trivial,r.1,rfl,r.2.2,g.first (equal _ _),g.veto (by decide) u.1 u.2⟩

end Rule30.ForwardLoom.Plait
