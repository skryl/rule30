import Rule30.Basic

namespace Rule30

/-- The bit at site `i` after `t` ticks depends only on the initial interval
`[i - t, i + t]`. This argument uses only the neighborhood radius. -/
theorem light_cone {x y : Row} {t : Nat} {i : Int}
    (agree : ∀ j, i - t ≤ j → j ≤ i + t → x j = y j) :
    run x t i = run y t i := by
  induction t generalizing i with
  | zero => exact agree i (by omega) (by omega)
  | succ t ih =>
    have nearby (k : Int) (hl : i - 1 ≤ k) (hr : k ≤ i + 1) :
        run x t k = run y t k :=
      ih (i := k) (fun j lo hi => agree j (by omega) (by omega))
    simp only [run, step, nearby (i-1) (by omega) (by omega),
      nearby i (by omega) (by omega), nearby (i+1) (by omega) (by omega)]

namespace LiteralQueue

/-- The queue starts at site `d` with one width-`w` block per bit, followed by
the `none` end marker. Cells outside these blocks are unconstrained. -/
def Displays {w : Nat} (code : Option Bool → Fin w → Bool)
    (x : Row) (d : Int) (u : List Bool) : Prop :=
  ∀ n ≤ u.length, ∀ k : Fin w, x (d + ↑(n * w) + k.val) = code (u[n]?) k

/-- If changing the head triggers an append, its influence must reach the
first appended block. The input rows may differ arbitrarily left of site `w`.
Here `u` is the common suffix after popping the head and `a :: v` is the
nonempty appendant. -/
theorem append_delay {w : Nat} {code : Option Bool → Fin w → Bool}
    {a : Bool} {u v : List Bool} {x y : Row} {t : Nat} {d : Int}
    (distinct : code none ≠ code (some a))
    (same : ∀ i ≥ (w : Int), x i = y i)
    (pop : Displays code (run x t) d u)
    (append : Displays code (run y t) d (u ++ (a :: v))) :
    d + ↑(u.length * w) < (w : Int) + t := by
  apply Int.lt_of_not_ge
  intro far
  apply distinct
  funext k
  have eq : run x t (d + ↑(u.length * w) + k.val) =
            run y t (d + ↑(u.length * w) + k.val) :=
    light_cone (fun j lo _ => same j (by omega))
  rw [pop u.length (Nat.le_refl _) k, append u.length (by simp) k,
    List.getElem?_eq_none (Nat.le_refl _),
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at eq
  exact eq

/-- No fixed duration and displacement suffice for all queue lengths if a
head change leaves every input site from `w` onward unchanged. This covers
literal input blocks with a common exterior, regardless of the output garbage. -/
theorem no_fixed_time_append {w : Nat} (hw : 0 < w)
    {code : Option Bool → Fin w → Bool} {a : Bool}
    (distinct : code none ≠ code (some a)) (v : List Bool)
    (enc : List Bool → Row)
    (same : ∀ u i, (w : Int) ≤ i → enc (false :: u) i = enc (true :: u) i)
    (t : Nat) (d : Int) :
    ¬ ∀ (head : Bool) (u : List Bool), Displays code (run (enc (head :: u)) t) d
      (if head then u ++ (a :: v) else u) := by
  intro sim
  let n := w + t + (-d).toNat
  let u := List.replicate n false
  have bound := append_delay (u := u) (v := v) distinct (same u) (sim false u) (sim true u)
  rw [show u.length = n from List.length_replicate] at bound
  have := Nat.le_mul_of_pos_right n hw
  unfold n at *
  omega

end LiteralQueue
end Rule30
