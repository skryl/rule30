import Rule30.BobbinLogicReturnWingsRackDistinct

/-! A successful Rack code must encode distance in a prefix-free way.
This applies before the first sweep and throughout the next 31 sweeps,
even between codes used in different configurations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Action (below)
set_option Elab.async false

/-- Two words lie on a common branch of the prefix tree. -/
def Aligned (x y : Tape) := x <+: y ∨ y <+: x

namespace Aligned
variable {x y a b c : Tape}

theorem sub (l : a <+: c) (r : b <+: c) (h : a.length ≤ b.length) : a <+: b := by
  obtain ⟨v,rfl⟩ := r
  rw [List.prefix_iff_eq_take,List.take_append_of_le_length h] at l
  exact List.prefix_iff_eq_take.mpr l

theorem both (l : x <+: c) (r : y <+: c) : Aligned x y := by
  rcases Nat.le_total x.length y.length with h|h
  · exact .inl (sub l r h)
  exact .inr (sub r l h)

theorem symm (h : Aligned x y) : Aligned y x := Or.symm h

theorem restrict (h : Aligned x y) (l : a <+: x) (r : b <+: y) : Aligned a b :=
  h.elim (fun w => both (l.trans w) r) (fun w => both l (r.trans w))

theorem strip (h : Aligned (c ++ x) (c ++ y)) : Aligned x y := by
  simpa only [Aligned,List.prefix_append_right_inj] using h

theorem run (h : Aligned x y) (s : Tape) : Aligned (below x s) (below y s) := by
  have p {u v : Tape} (j : u <+: v) : below u s <+: below v s := by
    obtain ⟨w,rfl⟩ := j
    rw [below.product]
    exact List.prefix_append _ _
  exact Or.imp p p h

theorem row (h : Aligned x y) (p : Digit) : Aligned (send p x).ones (send p y).ones :=
  h.run [p]

end Aligned

private theorem distinctFirst {x y : Tape} :
    ¬ Aligned (Suffix.rotate 1 (B ++ x)) (D ++ y) := by
  rintro (h|h)
  · have k := h.head (by simp [Suffix.rotate,show B≠[] by decide])
    exact (show (1 : Digit) ≠ 3 by decide) k
  have k := h.head (by simp [show D≠[] by decide])
  exact (show (3 : Digit) ≠ 1 by decide) k

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop}

/-- Different distances give incomparable prefixes after 31 sweeps. -/
theorem apart (h : Orbit p R) {t n v m : Nat} {g r : Code}
    (e : R t (n+1) g) (d : R v (m+1) r)
    {i j : Nat} (lt : i<j) (li : i+1<n) (le : j+1<m) :
    ¬ Aligned (carried (g (i+1))) (carried (r (j+1))) := by
  induction i generalizing j n g t m v r with
  | zero =>
    obtain ⟨f,s,_⟩ := h _ _ _ e
    obtain ⟨f',z,_⟩ := h _ _ _ d
    have u := promoteGap s li
    have y := promoteGap z le
    rw [show preceding true 0=true from rfl] at u
    rw [show preceding true j=false by simp [preceding,show j≠0 by omega]] at y
    intro w
    have v := w.row 1
    rw [show cursor true=0 from rfl,show side true=B from rfl,List.append_assoc] at u
    rw [show cursor false=1 from rfl,show side false=D from rfl,List.append_assoc] at y
    rw [Suffix.shifted _ 1,Suffix.offsets,u,y] at v
    exact distinctFirst v
  | succ i ih =>
    obtain ⟨f,s,u⟩ := h _ _ _ e
    obtain ⟨f',z,u'⟩ := h _ _ _ d
    have g1 := promoteGap s li
    have y := promoteGap z le
    intro w
    rw [show preceding true (i+1)=false from rfl] at g1
    rw [show preceding true j=false by simp [preceding,show j≠0 by omega]] at y
    have a := w.row (cursor false)
    rw [g1,y] at a
    have same : Aligned (f false (i+1)) (f' false j) :=
      (a.restrict (List.prefix_append _ _) (List.prefix_append _ _)).strip
    have r := u false
    have s' := u' false
    rw [show width n (HiddenTile.Ivy.Fifo.table p t) false=n by simp [width,add]] at r
    rw [show width m (HiddenTile.Ivy.Fifo.table p v) false=m by simp [width,add]] at s'
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        cases m with
        | zero => omega
        | succ m => exact ih r s' (j:=j) (by omega) (by omega) (by omega) (same.run _)

/-- The obstruction holds at any earlier cut through the same calculation. -/
theorem apartAt (h : Orbit p R) {t n v m : Nat} {g r : Code}
    (e : R t (n+1) g) (d : R v (m+1) r)
    {i j : Nat} (lt : i<j) (li : i+1<n) (le : j+1<m)
    {s : Tape} (q : s <+: port 0 false false) :
    ¬ Aligned (below (g (i+1)) s) (below (r (j+1)) s) := by
  obtain ⟨u,eq⟩ := q
  intro w
  apply apart h e d lt li le
  rw [carried,carried,←eq,below.append,below.append]
  exact w.run u

theorem prefixFree (h : Orbit p R) {t n v m : Nat} {g r : Code}
    (e : R t (n+1) g) (d : R v (m+1) r)
    {i j : Nat} (lt : i<j) (li : i+1<n) (le : j+1<m) :
    ¬ Aligned (g (i+1)) (r (j+1)) :=
  fun w => apart h e d lt li le (w.run _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
