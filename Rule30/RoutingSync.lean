import Rule30.RoutingTape

/-!
Synchronizing inverse cones. In the frame moving right, a 010 in
one row forces the initial cell at the left end of the triple.
Everything farther left is determined without the right extension.
A whole sequence of such triples gives a finite check on the width
of a buffer separating two independently prepared regions.
-/
namespace Rule30.Routing.Sync
open Rule30.Packet Plan.Packed

def slide (x : Row) (t : Nat) : Row := fun j => run x t (j+t)

theorem start (x : Row) : slide x 0 = x := by funext i; simp [slide,run]

theorem one (x : Row) (i : Int) :
    slide x 1 i = localRule (x i) (x (i+1)) (x (i+2)) := by
  simp [slide,run,step,show i+1+1=i+2 by omega]

theorem more (x : Row) (n : Nat) :
    slide x (n+1) = slide (slide x 1) n := by
  funext i
  induction n generalizing i with
  | zero => simp [start]
  | succ n ih =>
    have e (z : Row) (k : Nat) :
        slide z (k+1) i =
          localRule (slide z k i) (slide z k (i+1)) (slide z k (i+2)) := by
      unfold slide
      rw [run,step]
      congr 2 <;> omega
    rw [e x,e (slide x 1),ih,ih,ih]

/-- The rows agree arbitrarily far to the left. Their common part
between l and h has a prescribed background. -/
structure Strip (z x y : Row) (l h : Int) : Prop where
  same : ∀ i < h, x i = y i
  base : ∀ i, l ≤ i → i < h → x i = z i

theorem Strip.shrink {z x y : Row} {l h k : Int}
    (e : Strip z x y l h) (le : k ≤ h) : Strip z x y l k :=
  ⟨fun i hi => e.same i (by omega), fun i lo hi => e.base i lo (by omega)⟩

def Mark (z : Row) (p : Int) : Prop :=
  z p = false ∧ z (p+1) = true ∧ z (p+2) = false

private theorem forced {x : Row} {p : Int} (h : Mark (slide x 1) p) : x p = true := by
  have ok (a b c d e : Bool) :
      localRule a b c = false ∧ localRule b c d = true ∧ localRule c d e = false →
      a = true := by decide +revert
  simp only [Mark,one,show p+1+1=p+2 by omega,show p+1+2=p+3 by omega,
    show p+2+1=p+3 by omega] at h
  exact ok _ _ _ _ _ h

private theorem back {x y : Row} {i p : Int} (mark : Mark (slide x 1) p)
    (same : ∀ j, i ≤ j → j < p+3 → slide x 1 j = slide y 1 j)
    (before : i < p) : x i = y i := by
  have both : Mark (slide y 1) p := by
    unfold Mark
    rw [← same p (by omega) (by omega),← same (p+1) (by omega) (by omega),
      ← same (p+2) (by omega) (by omega)]
    exact mark
  have prev (a b c d e f : Bool) :
      localRule a b c = localRule d e f → b = e → (b = true ∨ c = f) → a = d :=
    by decide +revert
  have near : ∀ k : Nat, i ≤ p-k →
      x (p-k) = y (p-k) ∧ (x (p-k) = true ∨ x (p-k+1) = y (p-k+1)) := by
    intro k
    induction k with
    | zero => simp only [Int.natCast_zero,Int.sub_zero,forced mark,forced both]; simp
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      have e := same (p-↑(k+1)) hk (by omega)
      rw [one,one,show p-↑(k+1)+1 = p-k by omega,show p-↑(k+1)+2 = p-k+1 by omega] at e
      exact ⟨prev _ _ _ _ _ _ e h.1 h.2, Or.inr (by
        rw [show p-↑(k+1)+1=p-k by omega]; exact h.1)⟩
  have e := (near (p-i).toNat (by omega)).1
  rwa [show p-↑(p-i).toNat=i by omega] at e

theorem undo {z x y : Row} {l p : Int}
    (e : Strip (slide z 1) (slide x 1) (slide y 1) l (p+3))
    (mark : Mark (slide z 1) p) (low : l ≤ p) : Strip z x y l p := by
  have m : Mark (slide x 1) p := by
    unfold Mark
    rw [e.base p low (by omega),e.base (p+1) (by omega) (by omega),
      e.base (p+2) (by omega) (by omega)]
    exact mark
  exact ⟨fun i hi => back m (fun j _ => e.same j) hi,
    fun i lo hi => back m (fun j hj => e.base j (by omega)) hi⟩

/-- Check one 010 per tick. The positions must increase by at least
three in the right-moving frame. A strip ending at b on the last
row then determines a strip ending at a on the first row. -/
def test (n w a b : Nat) : List Nat → Bool
  | [] => decide (a ≤ b)
  | p::ps =>
    let u := update 1 w
    decide (a ≤ p ∧ p+5 ≤ n) && agree 3 (u >>> p) 2 && test (n-2) u (p+3) b ps

theorem check {n w a b : Nat} {z x y : Row} {l j : Int} {ps : List Nat}
    (ok : test n w a b ps = true) (word : Has z j n w) (early : l ≤ j+a)
    (final : Strip (slide z ps.length) (slide x ps.length) (slide y ps.length)
      l (j+b)) : Strip z x y l (j+a) := by
  induction ps generalizing n w a z x y with
  | nil =>
    simp only [test,decide_eq_true_eq] at ok
    simp only [List.length_nil,start] at final
    exact final.shrink (by omega)
  | cons p ps ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨lo,hi⟩,mark⟩,rest⟩ := ok
    have after : Has (slide z 1) j (n-2) (update 1 w) := by
      intro i h
      have e := word.after (m:=n-2) 1 (by omega) i h
      unfold slide
      rw [show j+i+↑(1:Nat)=j+↑(1:Nat)+i by omega]
      exact e
    have sample : Has (slide z 1) (j+p) 3 (update 1 w >>> p) := by
      intro i h
      rw [Nat.testBit_shiftRight,after _ (by omega)]
      congr 1
      omega
    have hit := sample.replace (m:=3) (by omega) mark
    have m : Mark (slide z 1) (j+p) := by
      have a0 := (hit 0 (by decide)).symm
      have a1 := (hit 1 (by decide)).symm
      have a2 := (hit 2 (by decide)).symm
      simp only [Int.natCast_zero,Int.add_zero] at a0
      exact ⟨a0,a1,a2⟩
    rw [List.length_cons,more z ps.length,more x ps.length,more y ps.length] at final
    have h := ih rest after (by omega) final
    rw [show j+↑(p+3) = j+p+3 by omega] at h
    exact (undo h m (by omega)).shrink (by omega)

end Rule30.Routing.Sync
