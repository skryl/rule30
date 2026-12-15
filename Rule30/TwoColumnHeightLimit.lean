import Rule30.TwoColumnHeight

/-!
Select the last visit to each newly attained X level before time t.
These visits all have distinct (program counter,Y) pairs. This gives
a quantitative bound for any allowed band of Y at high X levels.
-/
namespace Rule30.Two.Column.Path.Height
open Reach
open Ray (Table State Label)
variable {m : Nat} {p : Table m} {s : State m} {h t : Nat}

theorem size {α : Type} [DecidableEq α] (L : List α) (f : Nat → α) (n : Nat)
    (v : ∀ i, i<n → f i∈L) (d : ∀ i j, i<j → j<n → f i≠f j) : n≤L.length := by
  have g : ((List.range n).map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j a b e
    simp only [List.length_map,List.length_range] at b
    simp only [List.getElem_map,List.getElem_range]
    exact d _ _ e b
  have u := Pool.length_le (t:=L) g (by
    intro a e
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp e
    exact v i (List.mem_range.mp r))
  simpa using u

private theorem step_bound (p : Table m) (v : State m) : (step p v).x≤v.x+1 := by
  cases e : p v.pc <;> simp [step,e] <;> split <;> simp <;> omega

theorem cross (p : Table m) (s : State m) (t z : Nat) (v : s.x≤z)
    (w : z≤(stateAt p s t).x) :
    ∃ i, i≤t ∧ (stateAt p s i).x=z ∧ ∀ j, i<j → j≤t → z<(stateAt p s j).x := by
  induction t with
  | zero => exact ⟨0,by omega,Nat.le_antisymm v w,fun j a b => by omega⟩
  | succ t ih =>
    by_cases u : (stateAt p s (t+1)).x=z
    · exact ⟨t+1,by omega,u,fun j a b => by omega⟩
    have b := step_bound p (stateAt p s t)
    rw [← last] at b
    obtain ⟨i,k,e,f⟩ := ih (by omega)
    refine ⟨i,by omega,e,?_⟩
    intro j a d
    by_cases y : j=t+1
    · rw [y];omega
    exact f j a (by omega)

def domain (m n : Nat) := Pool.cross (Paths.labels m) (List.range n) Prod.mk

theorem volume (m n : Nat) : (domain m n).length=(m+1)*n := by
  rw [domain,Pool.cross_len,Paths.labels,List.length_ofFn,List.length_range]

theorem contains (q : Label m) {y n : Nat} (e : y<n) : (q,y)∈domain m n :=
  Pool.cross_mem _ (Pool.label_mem q) (List.mem_range.mpr e)

theorem limit (a : First.atStep p s h) (l : t≤h) (floor lo n : Nat)
    (u : s.x≤floor) (band : ∀ j, j≤t → floor<(stateAt p s j).x →
      lo≤(stateAt p s j).y ∧ (stateAt p s j).y<lo+n) :
    (stateAt p s t).x≤floor+(m+1)*n := by
  let k := (stateAt p s t).x-floor
  let P := fun i j => j≤t ∧ (stateAt p s j).x=floor+1+i ∧
     ∀ z, j<z → z≤t → floor+1+i<(stateAt p s z).x
  have ex (i : Nat) (e : i<k) : ∃ j, P i j :=
    cross p s t _ (by omega) (by unfold k at e;omega)
  let pos (i : Nat) := if f : i<k then Classical.choose (ex i f) else 0
  have spec (i : Nat) (e : i<k) : P i (pos i) := by
    rw [show pos i=Classical.choose (ex i e) by simp [pos,e]]
    exact Classical.choose_spec (ex i e)
  have bounds (i : Nat) (e : i<k) :=
    band (pos i) (spec i e).1 (by rw [(spec i e).2.1];omega)
  let f := fun i => ((stateAt p s (pos i)).pc,(stateAt p s (pos i)).y-lo)
  have y : k≤(domain m n).length := by
    apply size _ f
    · intro i e
      have b := bounds i e
      exact contains _ (by omega)
    intro i j d e same
    obtain ⟨qi,wi,fi⟩ := spec i (by omega)
    obtain ⟨qj,wj,fj⟩ := spec j e
    have ij : pos i<pos j := by
      rcases Nat.lt_trichotomy (pos i) (pos j) with lt|eq|gt
      · exact lt
      · rw [eq] at wi;omega
      have := fj _ gt qi
      omega
    have bi := bounds i (by omega)
    have bj := bounds j e
    simp only [f,Prod.mk.injEq] at same
    have r := falls a ij (Nat.le_trans qj l) same.1 (by omega) (by
      intro z x w
      by_cases b : z=pos i
      · rw [b,wi];omega
      have := fi z (by omega) (by omega)
      omega)
    omega
  rw [volume] at y
  unfold k at y
  omega

end Rule30.Two.Column.Path.Height
