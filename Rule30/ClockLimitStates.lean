import Rule30.ClockLimitResult

/-!
A direct state lower bound for every even input length. A reader
of the letters may know the length and use arbitrary transitions.
Even so, the summary of the first half needs at least m+1 values
for length 2m. The separator probes use the same length, template
and threshold throughout.
-/
namespace Rule30.ClockLimit

def sample (m : Nat) (i : Fin (m+1)) :=
  List.replicate i.val true ++ List.replicate (m-i.val) false

def probe (m : Nat) (j : Fin (m+1)) :=
  List.replicate j.val false ++ List.replicate (m-j.val) true

theorem same_size (m : Nat) (i j : Fin (m+1)) :
    (sample m i).length=m ∧ (probe m j).length=m := by
  simp only [sample,probe,List.length_append,List.length_replicate]
  omega

theorem order (m : Nat) (i j : Fin (m+1)) :
    Rings (encode (sample m i ++ probe m j) m) ↔ i≤j := by
  rw [threshold]
  simp [sample,probe,List.count_append,List.count_replicate,Fin.le_def]
  omega

/-- Any exact factorization through a stored summary of the first
half has a different summary for each count. -/
theorem distinct {A : Type} (m : Nat) (save : List Bool → A)
    (answer : A → List Bool → Prop)
    (ok : ∀ u v : List Bool, u.length=m → v.length=m →
      (answer (save u) v ↔ Rings (encode (u++v) m))) (i j : Fin (m+1))
    (eq : save (sample m i)=save (sample m j)) : i=j := by
  have e (a b : Fin (m+1)) : answer (save (sample m a)) (probe m b) ↔ a≤b :=
    (ok _ _ (same_size m a b).1 (same_size m a b).2).trans (order m a b)
  have a := (e i i).mpr (Fin.le_refl _)
  have b := (e j j).mpr (Fin.le_refl _)
  rw [eq] at a
  rw [←eq] at b
  have jle := (e j i).mp a
  have ile := (e i j).mp b
  omega

end Rule30.ClockLimit
