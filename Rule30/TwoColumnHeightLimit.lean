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

theorem peak {α : Type} [DecidableEq α] (p : Table m) (s : State m) (t floor : Nat)
    (u : s.x≤floor) (labels : List α) (tag : State m → α)
    (band : ∀ j, j≤t → floor<(stateAt p s j).x → tag (stateAt p s j)∈labels)
    (decreases : ∀ i j, i<j → j≤t → floor<(stateAt p s i).x →
      floor<(stateAt p s j).x → tag (stateAt p s i)=tag (stateAt p s j) →
      (∀ k, i≤k → k<j → 0<(stateAt p s k).x) →
      (stateAt p s j).x≤(stateAt p s i).x) :
    (stateAt p s t).x≤floor+labels.length := by
  let k := (stateAt p s t).x-floor
  let P := fun i j => j≤t ∧ (stateAt p s j).x=floor+1+i ∧
     ∀ z, j<z → z≤t → floor+1+i<(stateAt p s z).x
  have ex (i : Nat) (e : i<k) : ∃ j, P i j :=
    cross p s t _ (by omega) (by unfold k at e;omega)
  let pos (i : Nat) := if f : i<k then Classical.choose (ex i f) else 0
  have spec (i : Nat) (e : i<k) : P i (pos i) := by
    rw [show pos i=Classical.choose (ex i e) by simp [pos,e]]
    exact Classical.choose_spec (ex i e)
  have y : k≤labels.length := by
    apply size _ (fun i => tag (stateAt p s (pos i)))
    · intro i e
      exact band _ (spec i e).1 (by rw [(spec i e).2.1];omega)
    intro i j d e same
    obtain ⟨qi,wi,fi⟩ := spec i (by omega)
    obtain ⟨qj,wj,fj⟩ := spec j e
    have ij : pos i<pos j := by
      rcases Nat.lt_trichotomy (pos i) (pos j) with lt|eq|gt
      · exact lt
      · rw [eq] at wi;omega
      have := fj _ gt qi
      omega
    have r := decreases _ _ ij qj (by omega) (by omega) same (by
      intro z x w
      by_cases b : z=pos i
      · rw [b,wi];omega
      have := fi z (by omega) (by omega)
      omega)
    omega
  unfold k at y
  omega

theorem limit (a : First.atStep p s h) (l : t≤h) (floor lo n : Nat)
    (u : s.x≤floor) (band : ∀ j, j≤t → floor<(stateAt p s j).x →
      lo≤(stateAt p s j).y ∧ (stateAt p s j).y<lo+n) :
    (stateAt p s t).x≤floor+(m+1)*n := by
  rw [← volume]
  apply peak p s t floor u _ (fun c => (c.pc,c.y-lo))
  · intro j e v
    have := band j e v
    exact contains _ (by omega)
  intro i j d r y z w g
  have a0 := band i (by omega) y
  have a1 := band j r z
  simp only [Prod.mk.injEq] at w
  exact Nat.le_of_lt (falls a d (by omega) w.1 (by omega) g)

end Rule30.Two.Column.Path.Height
