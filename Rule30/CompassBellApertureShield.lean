import Rule30.CompassBellAperturePrefix

/-!
A closed family of thirteen-site prefixes for the four-tick aperture.
Every possible extension by four sites is included. Once reached,
these prefixes prevent any report, even if the upper tape is infinite.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

theorem advance_matches {m T x : Nat} {w : Tape} (a : Matches w (m+T) x) :
    Matches (advance T w) m (next T x) := by
  intro i hi
  have e := advance_agrees (m:=m) (T:=T) (v:=literal x) a i hi
  rw [written] at e
  exact e

theorem word_matches {m T x n : Nat} {w : Tape} (a : Matches w (m+T*n) x) :
    Matches (word T w n) m (tape T x n) := by
  induction n generalizing m with
  | zero => simpa [word,tape]
  | succ n ih =>
    rw [word,tape]
    apply advance_matches
    apply ih
    rw [show m+T+T*n=m+T*(n+1) by rw [Nat.mul_succ];omega]
    exact a

theorem Matches.shorten {w : Tape} {m x k : Nat} (a : Matches w m x) (h : k≤m) :
    Matches w k x := fun i hi => a _ (by omega)

theorem Matches.reduce {w : Tape} {m x : Nat} (a : Matches w m x) :
    Matches w m (x%2^m) := by
  intro i hi
  rw [a i hi,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem comparison {w : Tape} {m x T k : Nat} (a : Matches w m x) (h : 2+T*k≤m) :
    Test (word T w k) ↔
      (tape T x k).testBit 0=false ∧ (tape T x k).testBit 1=false :=
  (word_matches (a.shorten h)).test (by decide)

theorem before {w : Tape} {m x T n : Nat} (a : Matches w m x) (h : 2+T*n≤m)
    (q : ∀ j : Fin n, ¬ ((tape T x j).testBit 0=false ∧ (tape T x j).testBit 1=false)) :
    Waiting T w n := by
  intro k e g
  have c := Nat.mul_le_mul_left T (Nat.le_of_lt e)
  exact q ⟨k,e⟩ ((comparison (k:=k) a (by omega)).mp g)

namespace Shield

def safe : List Nat :=
  [429,454,685,710,1197,1734,1965,2758,3501,3757,3782,4013,4038,
   4525,4550,4781,4806,5293,5830,6061,6086,6573,6598,6829,6854,7597,7878,8109,8134]

def Inside (w : Tape) := ∃ x ∈ safe, Matches w 13 x

private def Valid (x : Nat) : Prop :=
  x<2^13 ∧ ¬ (x.testBit 0=false ∧ x.testBit 1=false) ∧
    ∀ j : Fin (2^4), next 4 (2^13*j.val+x)%2^13∈safe

private instance (x : Nat) : Decidable (Valid x) := by unfold Valid;infer_instance

private theorem checked : (safe.all fun x => decide (Valid x))=true := by
  decide +kernel

theorem invariant {w : Tape} (a : Inside w) : ¬Test w ∧ Inside (advance 4 w) := by
  obtain ⟨x,h,b⟩ := a
  have g : Valid x := of_decide_eq_true ((List.all_eq_true.mp checked) _ h)
  refine ⟨fun q => g.2.1 ((b.test (by decide)).mp q),?_⟩
  obtain ⟨j,u⟩ := b.extend g.1 4
  exact ⟨_,g.2.2 j,(advance_matches u).reduce⟩

theorem forever {w : Tape} (a : Inside w) (n : Nat) : Inside (word 4 w n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact (invariant ih).2

theorem silence {w : Tape} {n : Nat} (a : Waiting 4 w n) (b : Inside (word 4 w n)) :
    ¬∃ t, Heard (board 4 w) t := by
  rw [correct _ _ (by decide)]
  rintro ⟨k,g⟩
  by_cases h : k<n
  · exact a _ h g
  rw [show k=n+(k-n) by omega,word_add] at g
  exact (invariant (forever b (k-n))).1 g

theorem entry {w : Tape} {x n : Nat} (a : Matches w (13+4*n) x)
    (q : ∀ j : Fin n, ¬ ((tape 4 x j).testBit 0=false ∧ (tape 4 x j).testBit 1=false))
    (r : tape 4 x n%2^13∈safe) : ¬∃ t, Heard (board 4 w) t :=
  silence (before a (by omega) q) ⟨_,r,(word_matches a).reduce⟩

end Shield
end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
