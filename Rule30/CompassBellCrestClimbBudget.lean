import Rule30.CompassBellCrestClimb

/-!
An explicit patch bound depending only on the original tape
length. The two backgrounds remain the same for all inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)

theorem hitsLength (q : Phase) (u : Tape) : (hits q u).length=u.length := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => rw [hits,List.length_cons,ih,List.length_cons]

theorem directBound (qs : List Phase) : (direct qs).length≤1+qs.length := by
  rw [directSize]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

theorem lineSize (w : Word) (d : Nat) : (route w d).length≤1+3*w.length := by
  cases d with
  | zero =>
    rw [route]
    have h := directBound (original w)
    have b : (original w).length≤w.length := by
      rw [original,Uniform.population];exact List.count_le_length
    omega
  | succ d =>
    rw [route]
    split
    · rw [size]
      exact Nat.add_le_add_left (recordSize w).1 _
    split
    · have h := directBound (hits (start w) (line w))
      rw [hitsLength] at h
      exact Nat.le_trans h (Nat.add_le_add_left (upperSize w) _)
    rw [List.length_cons,List.length_nil];omega

theorem spentBound (w : Word) (d : Nat) : series.elapsed w d≤d*(1+3*w.length) := by
  induction d with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl 0
  | succ d ih =>
    rw [Series.next,Nat.succ_mul]
    exact Nat.add_le_add ih (lineSize w d)

theorem budget (w : Word) :
    code.left.bits.length=155 ∧ code.right.bits.length=2 ∧
      (code.data w).length≤945+6200*((depth w+1)*(1+3*w.length))+2*w.length := by
  have g := Dial.budget series.tests w
  have l : (series.tests w).length≤(depth w+1)*(1+3*w.length) := spentBound _ _
  exact ⟨g.1,g.2.1,Nat.le_trans (Nat.le_of_eq g.2.2.2) (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
