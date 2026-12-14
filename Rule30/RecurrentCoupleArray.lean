import Rule30.RecurrentCoupleTarget

/-!
Autonomous raw-input arrays. At checkpoint r the first 2n locations
still have three independently loaded cells apiece. Every one uses
its two operands to change the third cell at a common delay. The
last initial pair starts unbounded growth in the very same row.
-/
namespace Rule30.Recurrent.Couple

def mixed (n : Nat) (d : Nat → Pair) (v : Nat → Bool) :=
  targets (replace (panel quiet (2*n)) (2*n) d) v (2*n)

def array (n : Nat) (d : Nat → Pair) (v : Nat → Bool) := localRow (mixed n d v) (2*n)

theorem protects (n : Nat) (d : Nat → Pair) (v : Nat → Bool) :
    Shield (localRow (mixed n d v) (2*n)) (route (2*n)) ∧
    record (mixed n d v) (2*n) = d (2*n) ∧ Line.Blank (mixed n d v) := by
  have q := ((operated quiet (2*n)).replaced d).untouched v
  rwa [read_replace _ _ _ (Nat.le_refl _)] at q

theorem sides (n : Nat) (d : Nat → Pair) (v : Nat → Bool) :
    (∀ j < -278, array n d v j = tail j) ∧
    (∀ j ≥ 864+displacement n, array n d v j = false) := by
  have h := protects n d v
  constructor
  · have a := h.1
    rw [even] at a
    obtain ⟨z,q,u⟩ := a
    intro j lo
    exact (u j (by omega)).trans (q.left j lo)
  · intro j hi
    exact h.2.2 (j-displacement n) (by omega)

theorem fixed (n : Nat) (d f : Nat → Pair) (v u : Nat → Bool) (j : Int)
    (ps : ∀ i ≤ 2*n, j ≠ spot n i ∧ j ≠ spot n i+1)
    (ts : ∀ i < 2*n, j ≠ receiver n i) :
    array n d v j = array n f u j := by
  have free : ∀ i < 2*n, j-base sparse (2*n) ≠ far i := by
    intro i lt
    have z := ts i lt
    unfold receiver displacement at z
    omega
  unfold array localRow zoom mixed
  rw [only_targets _ _ _ _ free,only_targets _ _ _ _ free]
  exact static n d f j ps

theorem persistent {x : Row} (h : Line.Blank x) (n r : Nat) (j : Int)
    (lo : -base sparse n ≤ j) :
    advanceMany x n r j = x j := by
  have b (t : Nat) : Line.Blank (advanceMany x n t) := by
    induction t with
    | zero => exact h
    | succ t ih => exact ih.future _
  induction r with
  | zero => rfl
  | succ r ih =>
    have := distance (Nat.le_add_right n r)
    change -(19*(turns n:Int)) ≤ j at lo
    rw [advanceMany,wait,delay,Reread.fixed (b r) _ _ _ (by omega),ih]

theorem parallel (n : Nat) (d : Nat → Pair) (v : Nat → Bool) (r i : Nat) (lt : i < 2*n) :
    let y := Ruler.frame (array n d v) (timeAt n r)
    pair y (spot n i) = d i ∧ y (receiver n i) = v i ∧
    Ruler.frame y 37 (receiver n i) = (v i ^^ (law (d i) ^^ route i)) := by
  have a := (operated quiet (2*n)).replaced d
  have h := a.targeted v i lt
  dsimp only at h
  rw [read_replace _ _ _ (by omega)] at h
  have q := (protects n d v).2.2
  have b := apart lt
  have := read_bounds (route i)
  have := slot_bounds (route i)
  have t (j : Int) (lo : -base sparse (2*n) ≤ j) := persistent q (2*n) r j lo
  dsimp only [array]
  rw [shift,spots,address,receiver,relabel _ n,
    t _ (by unfold location;omega),t _ (by unfold location;omega),t _ (by unfold far;omega)]
  refine ⟨(address _ _).symm.trans h.1,h.2.1,?_⟩
  unfold localRow zoom
  rw [Line.translated_right,displacement,Int.add_sub_cancel]
  have z : Ruler.frame (advanceMany (mixed n d v) (2*n) r) 37 (far i) =
      Ruler.frame (mixed n d v) 37 (far i) := by
    apply Ruler.same (a:=far i) _ _ _ (Int.le_refl _)
    intro j lo
    exact t _ (by unfold far at lo;omega)
  rw [z]
  exact h.2.2

theorem extending (n : Nat) (d : Nat → Pair) (v : Nat → Bool) (r k : Nat) (le : k ≤ r) :
    let y := Ruler.frame (array n d v) (timeAt n r)
    let p := state (d (2*n)) k
    pair y (spot n (2*n+k)) = p ∧ Ruler.frame y 37 (receiver n (2*n+k)) = !(law p) := by
  let x := mixed n d v
  have b := protects n d v
  have a := advances b.1 k
  rw [b.2.1] at a
  have u := a.1.readable.report
  change Ruler.frame (localRow (advanceMany x (2*n) k) (2*n+k)) 37 _ =
    !(law (record (advanceMany x (2*n) k) (2*n+k))) at u
  rw [a.2] at u
  unfold localRow zoom at u
  rw [Line.translated_right] at u
  have clear (t : Nat) : Line.Blank (advanceMany x (2*n) t) := by
    induction t with
    | zero => exact b.2.2
    | succ t ih => exact ih.future _
  obtain ⟨t,eq⟩ : ∃ t, r=k+t := ⟨r-k,by omega⟩
  dsimp only [array]
  rw [shift,spots,eq,nested,stable (clear k) _ _ _ (Nat.le_refl _),a.2,receiver]
  refine ⟨rfl,?_⟩
  unfold localRow zoom
  rw [Line.translated_right,displacement,Int.add_sub_cancel]
  have := read_bounds (route (2*n+k))
  refine Eq.trans ?_ u
  apply Ruler.same (a:=far (2*n+k)) _ _ _ (Int.le_refl _)
  intro j lo
  exact persistent (clear k) _ _ _ (by unfold far at lo;omega)

end Rule30.Recurrent.Couple
