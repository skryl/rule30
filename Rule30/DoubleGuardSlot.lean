import Rule30.DoubleGuardChoice
import Rule30.DoubleGuardLinks

/-!
Each nonzero tag has a thirteen-step ending. Two bits are chosen to
avoid partial matches, then nine marker bits and two active-low tag
bits are installed in the terminal row. A zero tag simply appends
zero bits for the whole slot.
-/
namespace Rule30.Double.Guard

def mark (z : Nat) (tag : Fin 4) : Nat :=
  2048*power 11 z+167+512*(3-tag.val)

theorem mark_span (z : Nat) (t : Fin 4) : Span z (mark z t) 11 := by
  unfold Span mark
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem mark_low (z : Nat) (t : Fin 4) : mark z t % 512 = 167 := by
  unfold mark
  omega

theorem mark_read (z : Nat) {t : Fin 4} (nz : t.val≠0) : Match (mark z t) t.val := by
  rw [Match,observe,if_pos (mark_low z t),mark_low,Nat.shiftRight_eq_div_pow]
  unfold mark
  omega

private theorem portion {x k : Nat} (le : k≤9) (e : x%512=167) :
    (x >>> k)%2^(9-k)=167 >>> k := by
  have p : x%2^(k+(9-k))=167 := by rw [show k+(9-k)=9 by omega]; exact e
  rw [Nat.pow_add] at p
  rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, p,
    Nat.shiftRight_eq_div_pow]

/-- Two markers cannot be separated by one through six steps. -/
private theorem disjoint {d x y : Nat} (lo : 0<d) (hi : d≤6)
    (s : Span x y d) (h : y%512=167) : x%512≠167 := by
  have tab : ∀ k : Fin 7, ∀ u : Fin 64, 0<k.val →
      power k.val (167+512*u.val)%2^(9-k.val) ≠ 167 >>> k.val := by decide +kernel
  intro e
  obtain ⟨u,p⟩ := extend (w:=9) e 6
  apply tab ⟨d,by omega⟩ u lo
  change power d (167+2^9*u.val)%2^(9-d)=167 >>> d
  unfold Span at s
  rw [← power_low (show 9-d+2*d≤9+6 by omega) p, s]
  exact portion (by omega) h

private theorem clean {q z d : Nat} {t : Fin 4} (good : can z)
    (lo : 0<d) (hi : d≤11) (e : Span q (mark z t) d) : q%512≠167 := by
  by_cases near : d≤6
  · exact disjoint lo near e (mark_low z t)
  have s : Span z (mark z t) ((11-d)+d) := by
    rw [show 11-d+d=11 by omega]
    exact mark_span _ _
  have a : power (11-d) z=q >>> (11-d) := s.cut e
  intro h
  apply good ⟨11-d,by omega⟩
  change power (11-d) z % 2^(9-(11-d))=167 >>> (11-d)
  rw [a]
  exact portion (by omega) h

def guard (x : Nat) (t : Fin 4) : Nat :=
  mark (second (H x) (choose (H x))) t

private theorem end_span (x : Nat) (t : Fin 4) :
    Span (first (H x) (choose (H x))) (guard x t) 12 := by
  have lt := (chosen (H x)).2
  exact (Span.insert _ (choose (H x)/2) (by omega)).add
    (mark_span (second (H x) (choose (H x))) t)

theorem guard_span (x : Nat) (t : Fin 4) : Span x (guard x t) 13 :=
  (Span.insert x (choose (H x)%2) (by omega)).add (end_span x t)

theorem guard_read {x d q : Nat} {t : Fin 4} (nz : t.val≠0)
    (lt : d<13) (e : Span q (guard x t) d) :
    Match q (if d=0 then t.val else 0) := by
  by_cases h : d=0
  · subst d
    rw [e.zero, if_pos rfl]
    exact mark_read _ nz
  rw [if_neg h]
  apply miss
  by_cases far : d=12
  · subst d
    have a : Span (first (H x) (choose (H x))) (guard x t) (0+12) := end_span x t
    rw [← (a.cut e).zero]
    exact (chosen (H x)).1.1
  exact clean (t:=t) (chosen (H x)).1.2 (by omega) (by omega) e

/-- A slot with a gap of p ticks, followed by the guarded ending. -/
def slot (x p : Nat) (t : Fin 4) : Nat :=
  if t.val=0 then fill x (p+13) else guard (fill x p) t

theorem slot_span (x p : Nat) (t : Fin 4) : Span x (slot x p t) (p+13) := by
  unfold slot
  split
  · exact fill_span x _
  · exact (fill_span x p).add (guard_span _ _)

theorem slot_read {x p d q : Nat} {t : Fin 4}
    (lt : d<p+13) (e : Span q (slot x p t) d) :
    Match q (if d=0 then t.val else 0) := by
  unfold slot at e
  split at e
  · rename_i z
    rw [z,ite_self]
    exact miss (fill_clean lt e)
  rename_i nz
  by_cases short : d<13
  · exact guard_read nz short e
  rw [if_neg (show d≠0 by omega)]
  have a : Span q (guard (fill x p) t) (d-13+13) := by
    rw [show d-13+13=d by omega]
    exact e
  exact miss (fill_clean (d:=d-13) (n:=p) (by omega) (a.cut (guard_span _ _)))

end Rule30.Double.Guard
