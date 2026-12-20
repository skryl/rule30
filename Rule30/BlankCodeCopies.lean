import Rule30.BlankCodeSize

/-!
Discard the common grid. A row consists of nonoverlapping copies
of its first m letters, with arbitrary blank gaps between copies.
The starts in S are measured relative to the first high cell.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

structure Copies (m : Nat) (x : Row) (b : Int) (S : Int → Prop) : Prop where
  first : S 0
  separate : ∀i j, S i → S j → i<j → i+↑m≤j
  matchAt : ∀i, S i → Block m x b (b+i) true
  cover : ∀r, x (b+r)=true → ∃i, S i ∧ i≤r ∧ r<i+↑m

def Cut (m : Nat) (S : Int → Prop) (r : Int) :=
  ∀i, S i → i<r → i+↑m≤r

theorem Copies.start (q : Copies m x b S) (a : S r) : Cut m S r :=
  fun i v h => q.separate i r v a h

theorem Copies.stop (q : Copies m x b S) (a : S r) : Cut m S (r+↑m) := by
  intro i g h
  by_cases c : r<i
  · have := q.separate _ _ a g c
    omega
  omega

theorem Copies.blank (q : Copies m x b S) (c : Cut m S r) (e : ¬S r) :
    x (b+r)=false := by
  cases z : x (b+r)
  · rfl
  obtain ⟨i,d,a,h⟩ := q.cover r z
  have diff : i≠r := by intro eq;exact e (eq ▸ d)
  have := c i d (by omega)
  omega

theorem Cut.next (c : Cut m S r) (e : ¬S r) : Cut m S (r+1) := by
  intro i d a
  have u : i≠r := by intro h;exact e (h ▸ d)
  have := c i d (by omega)
  omega

theorem Copies.mark (q : Copies m x b S) (p : 8≤m) (a : Mark x b)
    (l : S r) : Mark x (b+r) := by
  have g : word x (b+r) 8=word x b 8 := by
    apply words_equal
    intro i hi
    rw [q.matchAt _ l _ (by omega) (by omega),Bool.true_and]
  rwa [Mark,g]

theorem Copies.anchor (q : Copies m (step x) b S) (p : 8≤m) (a : Mark (step x) b)
    (safe : Ends (step x) → Ends x) (r : Int) :
    ∃l : Int, r≤l ∧ PairOff x (b+l) := by
  by_cases v : ∃l : Int, r≤l ∧ S l
  · obtain ⟨i,l,z⟩ := v
    exact ⟨i,l,(q.mark p a z).before⟩
  have done : Ends (step x) := by
    refine ⟨b+r+↑m,fun i h => ?_⟩
    cases e : step x i
    · rfl
    obtain ⟨j,t,_,l⟩ := q.cover (i-b) (by rwa [show b+(i-b)=i by omega])
    exact False.elim (v ⟨j,by omega,t⟩)
  obtain ⟨i,e⟩ := safe done
  exact ⟨max r (i-b+1),by omega,e _ (by omega),e _ (by omega)⟩

theorem Copies.zeros (q : Copies m (step x) b S) (p : 8≤m) (a : Mark (step x) b)
    (safe : Ends (step x) → Ends x) (c : Cut m S r) : PairOff x (b+r) := by
  obtain ⟨l,h,z⟩ := q.anchor p a safe r
  have go (n : Nat) (i : Int) (e : l=i+↑n) (f : Cut m S i) : PairOff x (b+i) := by
    induction n generalizing i with
    | zero => rwa [←show l=i by omega]
    | succ n ih =>
      by_cases s : S i
      · exact (q.mark p a s).before
      have g : Block 1 (step x) b (b+i) false := by
        intro j r t
        rw [show j=0 by omega,Int.add_zero,q.blank f s,Bool.false_and]
      apply g.off
      rw [Int.natCast_one,Int.add_assoc]
      exact ih _ (by omega) (f.next s)
  exact go (l-r).toNat r (by omega) c

end Rule30.BlankCode
