import Rule30.TransitDifferences

/-!
Represent an action by its truth table on all assignments to a finite
strip. Appending a control pair acts triangularly on this table.
-/
namespace Rule30.Transit
open Arithmetic

def Equivalent (m : Nat) (w v : Word) := ∀ x, Agree m (scan w x) (scan v x)

variable {m : Nat} {u v w : Word}

theorem Equivalent.refl (m : Nat) (u : Word) : Equivalent m u u := fun _ _ _ => rfl

theorem Equivalent.symm (a : Equivalent m u v) : Equivalent m v u :=
  fun x i hi => (a x i hi).symm

theorem Equivalent.trans (a : Equivalent m u v) (b : Equivalent m v w) :
    Equivalent m u w := fun x i hi => (a x i hi).trans (b x i hi)

theorem Equivalent.append (a : Equivalent m u v) (z : Word) :
    Equivalent m (u++z) (v++z) := by
  intro x
  rw [scan_append,scan_append]
  exact (packet z).preserve (a x)

theorem Equivalent.prepend (a : Equivalent m u v) (z : Word) :
    Equivalent m (z++u) (z++v) := by
  intro x
  rw [scan_append,scan_append]
  exact a _

theorem Equivalent.cancel {z : Word} (a : Equivalent m (z++u) (z++v)) :
    Equivalent m u v := by
  intro x
  let y := iterate (scan z) (2^m - 1) x
  have q : Agree m (scan z y) x := by
    have e := (packet z).exponent m x
    have l : 2^m = 2^m-1+1 := by have := Nat.pow_pos (a:=2) (n:=m) (by decide); omega
    rw [l] at e
    exact e
  have eq := a y
  rw [scan_append,scan_append] at eq
  exact fun i hi => ((packet u).preserve q i hi).symm.trans
    ((eq i hi).trans ((packet v).preserve q i hi))

theorem equivalentKey (m : Nat) : Equivalent m [(true,false)] [(true,true)] := by
  intro x i _
  change (act (true,false) x i) = (act (true,true) x i)
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private def bitHead (d : Bool) (x : Tape) : Tape
  | 0 => d
  | i+1 => x i

private def samples : Nat → List Tape
  | 0 => [fun _ => false]
  | n+1 => (samples n).map (bitHead false) ++ (samples n).map (bitHead true)

private theorem samples_ok (n : Nat) (x : Tape) :
    ∃ y, y ∈ samples n ∧ Agree n x y := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => false, by simp [samples], fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨y,q,e⟩ := ih (fun i => x (i+1))
    refine ⟨bitHead (x 0) y, ?_, ?_⟩
    · rw [samples,List.mem_append]
      cases x 0
      · exact .inl (List.mem_map_of_mem q)
      · exact .inr (List.mem_map_of_mem q)
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => exact e i (by omega)

private def cell (i : Nat) (x : Tape) : Test := fun w => scan w x i

def table : Nat → List Test
  | 0 => []
  | m+1 => (samples (m+1)).map (cell m) ++ table m

theorem same_table (m : Nat) (u v : Word) : Same (table m) u v ↔ Equivalent m u v := by
  induction m with
  | zero => exact ⟨fun _ _ i hi => by omega, fun _ _ h => by simp [table] at h⟩
  | succ m ih =>
    constructor
    · intro a x i hi
      rw [table] at a
      by_cases lt : i < m
      · exact ih.mp (fun c h => a c (List.mem_append_right _ h)) x i lt
      obtain ⟨y,q,e⟩ := samples_ok (m+1) x
      have val : scan u y m = scan v y m :=
        a _ (List.mem_append_left _ (List.mem_map_of_mem (f:=cell m) q))
      rw [show i=m by omega]
      exact ((packet u).preserve e m (by omega)).trans
        (val.trans ((packet v).preserve e m (by omega)).symm)
    · intro e c h
      rw [table,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
        exact e x m (by omega)
      · exact ih.mpr (fun x i hi => e x i (by omega)) c h

theorem tri_table (m : Nat) : Tri (table m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [table]
    suffices ∀ s : List Tape, Tri (s.map (cell m) ++ table m) from this _
    intro s
    induction s with
    | nil => exact ih
    | cons x s hi =>
      rw [List.map_cons,List.cons_append,Tri]
      refine ⟨hi, ?_⟩
      intro k u v e
      have h := (same_table m u v).mp (fun c h => e _ (List.mem_append_right _ h))
      have q := control k (scan u x) (scan v x) m (h x)
      unfold diff cell
      rw [scan_append,scan_append]
      exact (show ∀ a b c d : Bool, (c ^^ d) = (a ^^ b) →
        (a ^^ c) = (b ^^ d) by decide) _ _ _ _ q

end Rule30.Transit
