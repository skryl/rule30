import Rule30.CompassQueueFirst

/-! Replace the left part of a Queue installation with a new carrier.
Every original tap through k is untouched. A changed cell at each
dyadic offset lets us find all deeper taps on the new board. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Ruler (frame)

structure Splice where
  u : Row
  q : Panel
  E : Nat
  k : Nat
  h : ∀ i≥q.tap k, u i=q.stream E i
  B : Nat → Nat
  L : ∀ j, frame u (q.P*2^j) (q.tap k-↑(B j)) ≠ u (q.tap k-↑(B j))

namespace Splice
variable (s : Splice)

def row (n : Nat) := s.q.after s.u n
def delta (j d : Nat) := s.row (2^j) (s.q.source-↑d) ^^ s.u (s.q.source-↑d)
def bound (j : Nat) := s.q.distance s.k + s.B j
def distance (j : Nat) := Odometer.first (s.delta j) (s.bound j)
def tap (j : Nat) := s.q.source-↑(s.distance j)

theorem zero : s.row 0=s.u := s.q.origin _

theorem add (m n : Nat) : s.row (m+n)=s.q.after (s.row m) n := s.q.plus ..

theorem preserved (n : Nat) (i : Int) (h : s.q.tap s.k≤i) :
    s.row n i=s.q.stream (s.E+n) i := by
  rw [←s.q.clock]
  exact Ruler.same s.h _ i h

theorem alive (j : Nat) : s.delta j (s.bound j)=true := by
  rw [delta,bound,Int.natCast_add,←Int.sub_sub,(s.q.geometry _).2.1]
  apply (show ∀ a b : Bool,a≠b → (a ^^ b)=true by decide)
  exact s.L j

theorem change (j : Nat) : Rightmost (s.row (2^j)) s.u (s.tap j) := by
  obtain ⟨b,w,h⟩ := Odometer.first_spec (s.delta j) (s.bound j)
  constructor
  · intro p
    have z : s.delta j (s.distance j)=false := by
      rw [delta,show s.q.source-↑(s.distance j)=s.tap j from rfl,p,Bool.xor_self]
    have e : s.distance j=s.bound j := h z
    rw [e,s.alive] at z
    contradiction
  intro i gt
  by_cases c : i≤s.q.source
  · have g : (s.q.source-i).toNat<s.distance j := by unfold tap at gt;omega
    have z : s.delta j (s.q.source-i).toNat=false := w _ g
    rw [delta,show s.q.source-↑(s.q.source-i).toNat=i by omega] at z
    exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ z
  have v := s.q.geometry s.k
  rw [s.preserved _ _ (by omega),s.h _ (by omega)]
  exact (s.q.cell _ j).2 _ (by have := s.q.geometry j;omega)

theorem front (n j : Nat) : Rightmost (s.row (n+2^j)) (s.row n) (s.tap j) := by
  rw [Nat.add_comm,s.add]
  exact Ruler.front (s.change j) _

theorem early (j : Nat) (h : j≤s.k) : s.tap j=s.q.tap j := by
  have e : s.q.tap s.k≤s.q.tap j := by
    rcases Nat.eq_or_lt_of_le h with rfl|v
    · exact Int.le_refl _
    exact Int.le_of_lt (s.q.decreasing v)
  rcases Int.lt_trichotomy (s.tap j) (s.q.tap j) with a|a|a
  · have z := (s.change j).2 _ a
    rw [s.preserved _ _ e,s.h _ e] at z
    exact False.elim ((s.q.cell _ _).1 z)
  · exact a
  have z := (s.change j).1
  rw [s.preserved _ _ (by omega),s.h _ (by omega)] at z
  exact False.elim (z ((s.q.cell _ j).2 _ a))

theorem decrease (j : Nat) : s.tap (j+1)<s.tap j := by
  have h := (s.change (j+1)).1
  rw [Nat.pow_succ,Nat.mul_two] at h
  have a := s.front (2^j) j
  have b := s.change j
  rcases Int.lt_trichotomy (s.tap (j+1)) (s.tap j) with v|v|v
  · exact v
  · rw [v] at h
    exact False.elim (h (by rw [Bool.eq_not_of_ne a.1,Bool.eq_not_of_ne b.1,Bool.not_not]))
  exact False.elim (h ((a.2 _ v).trans (b.2 _ v)))

theorem decreasing {j k : Nat} (e : j<k) : s.tap k<s.tap j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j=k
    · rw [eq];exact s.decrease k
    exact Int.lt_trans (s.decrease k) (ih (by omega))

theorem below (j : Nat) : s.tap j<s.q.source := by
  have z := s.early 0 (Nat.zero_le _)
  have a := s.q.geometry 0
  by_cases e : j=0
  · rw [e,z];omega
  have := s.decreasing (show 0<j by omega)
  omega

end Splice
end Rule30.Rotor.Front.Pair.Compass.Queue
