import Rule30.ForwardLocal

/-!
A waiting pair travels east. A second, temporary pair starts at
the source and goes west. They meet after h ticks because their
initial separation is 2h. Neither head measures that separation.
All tests are on the two currently occupied cells and coincidence.
-/
namespace Rule30.ForwardScout
open Rotor.Front.Pair.Compass
open CTS (Program)
open ForwardTandem (Aligned Film Cursor)
open ForwardDuet (distance)
open ForwardLocal (lag left)

/-- The scout starts at rays -3,-2. The argument i is elapsed time,
so it sees just the pair at sites -3-i,-2-i on the current row.
Only coincidence (i=h) allows the short final test. -/
def good (h : Nat) (l : Bool) (x : Row) (i : Nat) :=
  run x i (-2-↑i)=true ∧ ((i≠h ∨ l=true) → run x i (-2-↑i-1)=false)

def hit (h : Nat) (l : Bool) (x : Row) :=
  ∀ i≤h, good h l x i

def miss (h : Nat) (l : Bool) (x : Row) (i : Nat) :=
  i≤h ∧ ¬good h l x i ∧ ∀ k<i, good h l x k

variable {h i j : Nat} {l : Bool} {x : Row}

theorem hit_not_miss (u : hit h l x) (w : miss h l x i) : False := w.2.1 (u i w.1)

theorem miss_unique (u : miss h l x i) (v : miss h l x j) : i=j := by
  by_cases e : i<j
  · exact False.elim (u.2.1 (v.2.2 _ e))
  by_cases f : j<i
  · exact False.elim (v.2.1 (u.2.2 _ f))
  omega

/-- The scout and the eastern pair move at unit speed in ordinary
coordinates. Positions enter only in the equality test. -/
theorem meeting (t : Int) (h i : Nat) :
    t-2-↑i=t-2-2*↑h+↑i ↔ i=h := by omega

variable {p : Program} {L : Film} {a b : Cursor} {s : Nat}

theorem deeper (g : Aligned p L b s) (e : distance a<distance b) :
    hit (lag a) (left a) (L b.time) := by
  obtain ⟨u,v⟩ := (ForwardDuet.gap g).contact (ForwardDuet.live g)
  intro i hi
  unfold lag at hi
  by_cases k : i<distance b/2
  · exact ⟨(u i k).2,fun _ => (u i k).1⟩
  have k' : distance b%2≠0 := by omega
  rw [if_neg k'] at v
  have p0 : distance a%2≠1 := by omega
  rw [show i=distance b/2 by omega]
  refine ⟨v.2,?_⟩
  unfold lag left
  rw [decide_eq_false p0]
  rintro (d|d)
  · omega
  contradiction

theorem shallow (g : Aligned p L b s) (e : distance b≤distance a) :
    miss (lag a) (left a) (L b.time) (lag b) := by
  obtain ⟨u,v⟩ := (ForwardDuet.gap g).contact (ForwardDuet.live g)
  refine ⟨by unfold lag; omega,?_,?_⟩
  · unfold good lag left
    rintro ⟨r,w⟩
    by_cases k : distance b%2=0
    · rw [if_pos k] at v
      rw [v] at r
      contradiction
    rw [if_neg k] at v
    have z := w (by
      by_cases c : distance b/2=distance a/2
      · exact Or.inr (decide_eq_true (by omega))
      exact Or.inl c)
    rw [v.1] at z
    contradiction
  intro i hi
  exact ⟨(u i hi).2,fun _ => (u i hi).1⟩

end Rule30.ForwardScout
