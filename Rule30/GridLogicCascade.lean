import Rule30.GridLogicTwice

/-!
Choose a four-input function before any data arrives. On every
assignment the same site holds that function, a fresh XOR and a
masked product at three successive fixed dates. Both direct links
always respond when the old cell alone is changed.

When testing the full four-tick link from the function to the
product, at least two of the four possible first pairs of fresh
digits give a response. Exactly three pairs allow a third two-tick
link at the station.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Wire.Head (flip)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem compile (f : Input → Bool) :
    ∃ k : Key,∀ s : Input,∃ b : Bool,∃ m : Product.Mask,∀ w : Digits,
      let x := twice k s w
      let y := run x 49
      let z := run x 51
      x (-49)=false ∧ y 1=f s ∧ twoLink y ∧ z 1=(f s ^^ b ^^ w 0) ∧
        twoLink z ∧ run x 53 1=Product.applyGate m (z 1) (w 1) (w 2) := by
  let k : Key := truthIndex f
  refine ⟨k,fun s => ?_⟩
  obtain ⟨m,g⟩ := inputs twice_check k s
  refine ⟨bias twiceCode k s,m,fun w => ?_⟩
  have e : value k s=f s := packed f s
  obtain ⟨a,b,c,d,t⟩ := g w
  rw [a,e] at c
  exact ⟨common k s w,a.trans e,b,c,d,t⟩

theorem both_pairs (k : Key) (s : Input) (w : Digits) :
    let row := fun u => run (twice k s u) 49
    successful (row w) (row (flip w 0)) (row (flip w 1)) (row (flip (flip w 0) 1)) := by
  obtain ⟨_,a,b⟩ := verified twice_check k s w
  exact options (at_entry twiceCode k s w 0) (at_entry twiceCode k s w 1)
    (at_entry twiceCode k s (flip w 0) 1) a b

/-- At most one change to one of the first two fresh digits
suffices to see the original function cell four ticks later. -/
theorem single_change (k : Key) (s : Input) (w : Digits) :
    let valid := fun u => reaches (run (twice k s u) 49)
    valid w ∨ valid (flip w 0) ∨ valid (flip w 1) := by
  rcases both_pairs k s w with (⟨a|a,_⟩|⟨a|a,_⟩)
  · exact Or.inl a
  · exact Or.inr (Or.inr a)
  · exact Or.inl a
  exact Or.inr (Or.inl a)

theorem exact_count {x y z v : Row} (a : Rightmost x y (-1))
    (b : Rightmost x z (-2)) (c : Rightmost y v (-2)) :
    (awake (run x 4)).toNat + (awake (run y 4)).toNat +
    (awake (run z 4)).toNat + (awake (run v 4)).toNat=3 := by
  have hi : Rightmost (run x 4) (run y 4) 3 := a.after 4
  have lo : Rightmost (run x 4) (run z 4) 2 := b.after 4
  have alt : Rightmost (run y 4) (run v 4) 2 := c.after 4
  have change : ∀ a b : Bool,a≠b → b= !a := by decide
  unfold awake
  rw [←lo.2 3 (by decide),←alt.2 3 (by decide),change _ _ hi.1,
    change _ _ lo.1,change _ _ alt.1]
  exact (show ∀ a b c : Bool,(a || b).toNat+(c || !b).toNat+
    (!a || b).toNat+(!c || !b).toNat=3 by decide) _ _ _

theorem third_count (k : Key) (s : Input) (w : Digits) :
    let ok := fun u => (awake (run (twice k s u) 53)).toNat
    ok w + ok (flip w 0) + ok (flip w 1) + ok (flip (flip w 0) 1)=3 :=
  exact_count (at_entry twiceCode k s w 0) (at_entry twiceCode k s w 1)
    (at_entry twiceCode k s (flip w 0) 1)

end Rule30.Grid.Logic
