import Rule30.BlankCodeInvert

/-!
A legal row with a marked edge has an earlier layout on the same
sequence of symbols. The only exception needed below is the first
transition from unbounded support to a row ending in zeros.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

theorem Layout.east (q : Layout m x b s) (p : 0<m) {k : Int}
    (no : ∀l, k≤l → s l=false) : Ends x := by
  refine ⟨b+k*↑m,fun i h => ?_⟩
  have pos : 0<(m:Int) := by omega
  have z := q ((i-b)/↑m) ((i-b)%↑m) (Int.emod_nonneg _ (by omega))
    (Int.emod_lt_of_pos _ pos)
  rw [no _ ((Int.le_ediv_iff_mul_le pos).mpr (by omega)),Bool.false_and,
    Int.add_assoc,Int.mul_comm,Int.ediv_add_emod,show b+(i-b)=i by omega] at z
  exact z

theorem Layout.anchor (q : Layout m (step x) b s) (p : 8≤m) (a : Mark (step x) b)
    (safe : Ends (step x) → Ends x) (k : Int) :
    ∃l : Int, k≤l ∧ PairOff x (b+l*↑m) := by
  by_cases v : ∃l : Int, k≤l ∧ s l=true
  · obtain ⟨i,l,z⟩ := v
    exact ⟨i,l,(q.mark p a z).before⟩
  have no (l : Int) (r : k≤l) : s l=false := by
    cases e : s l
    · rfl
    · exact False.elim (v ⟨l,r,e⟩)
  obtain ⟨r,f⟩ := safe (q.east (by omega) no)
  let l := max (max k 0) (r-b+1)
  have bound : l≤l*↑m := by
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (show 1≤(m:Int) by omega) (show 0≤l by unfold l;omega)
  refine ⟨l,by unfold l;omega,f _ ?_,f _ ?_⟩ <;> unfold l at * <;> omega

theorem Layout.zeros (q : Layout m (step x) b s) (p : 8≤m) (a : Mark (step x) b)
    (safe : Ends (step x) → Ends x) (k : Int) :
    PairOff x (b+k*↑m) := by
  obtain ⟨l,h,z⟩ := q.anchor p a safe k
  have go (n : Nat) : PairOff x (b+(l-↑n)*↑m) := by
    induction n with
    | zero => simpa using z
    | succ n ih =>
      let i := l-↑(n+1)
      change PairOff x (b+i*↑m)
      cases e : s i
      · have w : Block m (step x) b (b+i*↑m) false := by
          rw [←e]; exact q i
        apply w.off
        rwa [Int.add_assoc,show i*↑m+↑m=(l-↑n)*↑m by
          rw [show l-↑n=i+1 by unfold i;omega,Int.add_mul,Int.one_mul]]
      exact (q.mark p a e).before
  have g := go (l-k).toNat
  rwa [show l-↑(l-k).toNat=k by omega] at g

theorem Layout.pull (q : Layout m (step x) b s) (p : 8≤m) (a : Mark (step x) b)
    (safe : Ends (step x) → Ends x) :
    Layout m x (b+1) s ∧ PairOff x (b+↑m) := by
  have v : PairOff x (b+↑m) := by simpa using q.zeros p a safe 1
  refine ⟨fun k i l r => ?_,v⟩
  have u : PairOff x (b+k*↑m+↑m) := by
    simpa only [Int.add_mul,Int.one_mul,Int.add_assoc] using q.zeros p a safe (k+1)
  have e : Block m (step x) b (b+k*↑m) (s k) := q k
  rw [show b+1+k*↑m=b+k*↑m+1 by omega]
  exact e.lift v u i l r

end Rule30.BlankCode
