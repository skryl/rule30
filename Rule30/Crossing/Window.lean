import Rule30.Crossing.Feedback

/-!
A finite bank window supports writes and their causal diagnostics
using only the stated cells. An arbitrary suffix can follow the pair.
A bank view can therefore be reused inside another controller's wake.
-/
namespace Rule30.PhaseReader.Memory.Route.Cycle
open MovingCounter Packet Plan.Packed Routing Strip
open Connect (local_eq turn_eq)

def Window (x : Row) (r : Nat) (u v : Bool) :=
  (∀ i : Int, -52*r ≤ i → i < 0 → x i = write field i) ∧ Has x 0 13 (pair u v)

def extend (x : Row) (r : Nat) : Row := fun i =>
  if -52*r ≤ i then x i else write field i

def Above (x y : Row) (r : Nat) :=
  ∀ i : Int, -52*r ≤ i → x i = y i

variable {x y : Row} {r s : Nat} {u v : Bool}

theorem Recorded.window (h : Recorded x u v) (r : Nat) : Window x r u v :=
  ⟨fun i _ hi => h.1 i hi,h.2⟩

theorem Window.same (h : Window x r u v)
    (eq : ∀ i : Int, -52*r ≤ i → i ≤ 12 → y i = x i) : Window y r u v := by
  refine ⟨fun i lo hi => (eq i lo (by omega)).trans (h.1 i lo hi),?_⟩
  intro i hi
  rw [eq _ (by omega) (by omega)]
  exact h.2 i hi

theorem Window.cut (h : Window x r u v) (le : s ≤ r) : Window x s u v :=
  ⟨fun i lo hi => h.1 i (by omega) hi,h.2⟩

theorem Window.rewrite (h : Window x r u v) (a b : Bool) :
    Window (change x a b) r a b :=
  ⟨fun i lo hi => (change_same x a b _ hi).symm.trans (h.1 i lo hi),change_input h.2 a b⟩

theorem Window.fill (h : Window x r u v) : Recorded (extend x r) u v := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [extend]
    split
    · exact h.1 i (by omega) hi
    rfl
  intro i hi
  rw [extend,if_pos (by omega)]
  exact h.2 i hi

theorem above (x : Row) (r : Nat) : Above x (extend x r) r :=
  fun _ lo => (if_pos lo).symm

theorem Above.evolve (h : Above x y r) (t : Nat) : Above (front x t) (front y t) r := by
  intro i hi
  apply light_cone
  intro j lo _
  exact h j (by omega)

theorem Above.change (h : Above x y r) (a b : Bool) :
    Above (Cycle.change x a b) (Cycle.change y a b) r := by
  intro i hi
  rw [Cycle.change,Cycle.change,h _ hi]

/-- A finite window may be smaller at the next return. The entire
remaining window, including its program, is still valid for rewriting. -/
theorem Window.back (h : Window x r u v) (m : Nat)
    (le : 2+u.toNat-v.toNat+3*m+s ≤ r) :
    Window (stride x (2+u.toNat-v.toNat+3*m)) s true false := by
  rw [← wait] at le ⊢
  apply (h.fill.back m).window s |>.same
  intro i lo _
  exact (above x r).evolve _ _ (by omega)

theorem Window.cells (h : Window x r u v) :
    x 0 = u ∧ x 4 = v ∧ front x 5 0 = (u ^^ v) ∧ front x 5 4 = v := by
  rw [above x r 0 (by omega),above x r 4 (by omega),
      (above x r).evolve 5 0 (by omega),(above x r).evolve 5 4 (by omega)]
  exact h.fill.cells

theorem Window.output (h : Window x r u v) (m : Nat) (le : 1+3*m ≤ r) :
    let t := 32+108*m
    let j := -14-48*(m:Int)
    run x t j = (!u && v) ∧ run x t (j+4) = (u && !v) := by
  intro t j
  have eq (i : Int) (lo : j ≤ i) : run x t i = run (extend x r) t i := by
    apply light_cone
    intro k lt _
    exact above x r _ (by unfold j t at *;omega)
  rw [eq j (by omega),eq (j+4) (by omega)]
  exact observed _ h.fill m

theorem Window.again (h : Window x r u v) (b e : Bool) (m : Nat)
    (le : 1+3*m ≤ r) :
    let y := change (front x 5) b e
    let t := 27+108*m
    let j := -19-48*(m:Int)
    run y t j = (!u && v) ∧ run y t (j+4) = (u && !v && b) := by
  intro y t j
  have match' := ((above x r).evolve 5).change b e
  have eq (i : Int) (lo : j ≤ i) :
      run y t i = run (change (front (extend x r) 5) b e) t i := by
    apply light_cone
    intro k lt _
    exact match' _ (by unfold j t at *;omega)
  rw [eq j (by omega),eq (j+4) (by omega)]
  exact third h.fill b e m

end Rule30.PhaseReader.Memory.Route.Cycle
