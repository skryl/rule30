import Rule30.DoubleTapeByte

/-! Restore an arbitrary extra 86 cells together with the three-bit
countdown. The period is a conservative bound from the even-return
lemma and is independent of all eight data bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
open Ruler

def factor : Nat := 2^57
def period := 1034240*factor

theorem period_eq : period=2020*2^66 := by decide

variable {x : Row} {n m : Nat} {p a b c d e f g h : Bool}

private def nominal (x : Row) (p a b c : Bool) : Row :=
  fun j => if j<180 then x j else reference p a b c j

private theorem nominal.agree (x : Row) (p a b c : Bool) (j : Int) (lo : 180≤j) :
    nominal x p a b c j=reference p a b c j := if_neg (by omega)

private theorem nominal.rest (x : Row) (p a b c : Bool) :
    Returns (nominal x p a b c) 94 period := by
  have high : Returns (nominal x p a b c) 184 129280 := by
    intro j hj
    rw [Ruler.same (nominal.agree x p a b c) _ _ (by omega),
      nominal.agree x p a b c j (by omega),reference.high p a b c _ hj]
  exact density high (by decide) 30

private theorem sameBelow (s : State x n p a b c) (t : Nat) (le : t≤1034240*n) :
    ∀ j<180, frame x t j=frame (nominal x p a b c) t j := by
  induction t with
  | zero =>
    intro j hj
    rw [Ruler.origin,Ruler.origin,nominal,if_pos hj]
  | succ t ih =>
    have all (j : Int) (hj : j≤181) : frame x t j=frame (nominal x p a b c) t j := by
      by_cases low : j<180
      · exact ih (by omega) j low
      rw [s.before _ (by omega) _ (by omega) (by omega),
        Ruler.same (nominal.agree x p a b c) _ _ (by omega)]
    intro j hj
    rw [add,add,tick,tick,all j (by omega),all (j+1) (by omega),all (j+2) (by omega)]

theorem below (s : State x (factor*n) p a b c) (le : m≤n) (j : Int) (lo : 94≤j)
    (hi : j<180) : frame x (period*m) j=x j := by
  have bound : period*m≤1034240*(factor*n) := by
    rw [period,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
  rw [sameBelow s _ bound _ hi]
  have r := (nominal.rest x p a b c).repeatAt m 0 j lo
  rw [Nat.add_zero,Ruler.origin,nominal,if_pos hi] at r
  exact r

theorem Ready.restore (s : Ready x (factor*n) p a b c d e f g h) (le : m≤n) :
    Ready (frame x (period*m)) (factor*(n-m)) p a b c d e f g h := by
  have high := s.1.1.restore (Nat.mul_le_mul_left factor le)
  rw [←Nat.mul_assoc,←Nat.mul_sub] at high
  refine ⟨⟨high,?_⟩,?_⟩
  · intro i hi
    rw [below s.1.1 le _ (by omega) (by omega)]
    exact s.1.2 i hi
  intro i hi
  rw [below s.1.1 le _ (by omega) (by omega)]
  exact s.2 i hi

theorem Ready.copy {y : Row} (s : Ready x n p a b c d e f g h)
    (eq : ∀ j≥94, y j=x j) : Ready y n p a b c d e f g h := by
  refine ⟨⟨s.1.1.copy (fun _ hi => eq _ (by omega)),?_⟩,?_⟩
  · intro i hi
    exact (eq _ (by omega)).trans (s.1.2 i hi)
  intro i hi
  exact (eq _ (by omega)).trans (s.2 i hi)

theorem Ready.shorten (s : Ready x n p a b c d e f g h) (lt : m<n) :
    x (site m)=true ∧ Ready (clear x (site m)) m p a b c d e f g h := by
  obtain ⟨u,v⟩ := s.1.1.shorten lt
  refine ⟨u,⟨v,?_⟩,?_⟩
  · intro i hi
    rw [clear,if_neg (by unfold site;omega)]
    exact s.1.2 i hi
  intro i hi
  rw [clear,if_neg (by unfold site;omega)]
  exact s.2 i hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
