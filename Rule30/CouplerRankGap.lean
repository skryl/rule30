import Rule30.WatchHeadCanalNeedleReject

/-! An edit in the interior of a gap between consecutive taps
cannot be a valid change of parsed state. This statement uses a
fixed clock on both rows, and allows arbitrary changes farther west. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)

variable {c : Clock} {n m j k r : Nat} {u v : Word} {x : Row} {d : Int}

private theorem extendForward {s : Nat}
    (a : ∀i≥c.tap r, i≤c.d → c.row (n+s) i=c.row n i) :
    c.matchesAt (c.row (n+s)) (c.row n) (r+1)=true := by
  have e := (c.period n s r).mp ((c.band ..).mpr (fun i f => a i (Int.le_of_lt f)))
  obtain ⟨w,rfl⟩ := e
  have g := a (c.tap r) (Int.le_refl _) (by unfold Clock.tap;omega)
  rw [c.stride] at g
  have h : w%2≠1 := by
    intro l
    rw [decide_eq_true l,Bool.xor_true] at g
    simp at g
  apply (c.period ..).mpr
  refine ⟨w/2,?_⟩
  rw [Nat.pow_succ,Nat.mul_assoc,show 2*(w/2)=w by omega]

theorem extend (a : ∀i≥c.tap r, i≤c.d → c.row m i=c.row n i) :
    c.matchesAt (c.row m) (c.row n) (r+1)=true := by
  rcases Nat.le_total n m with h|h
  · obtain ⟨_,rfl⟩ := Nat.exists_eq_add_of_le h
    exact extendForward a
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [c.residue,eq_comm,←c.residue]
  exact extendForward (fun i l f => (a i l f).symm)

theorem noGap (h : Rightmost x (c.row n) d) (e : c.tap (r+1)<d) (f : d<c.tap r)
    (l : r+1≤bits c m k v) : ¬parse c m x k v=true := by
  intro p
  let s := c.offset (age k v) (bits c m k v)
  have z : ∀i>c.tap (bits c m k v), i≤c.d → x i=c.row s i := (c.band ..).mp p
  have t : c.tap (bits c m k v)<d := by
    rcases Nat.eq_or_lt_of_le l with g|g
    · rwa [←g]
    exact Int.lt_trans (c.decreasing g) e
  have a : ∀i≥c.tap r, i≤c.d → c.row s i=c.row n i := by
    intro i g y
    exact (z i (by omega) y).symm.trans (h.2 i (by omega))
  have b : d≤c.d := by unfold Clock.tap at f;omega
  exact h.1 ((z d t b).trans ((c.band ..).mp (extend a) d e b))

end Rule30.Coupler.Rank
