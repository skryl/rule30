import Rule30.BobbinLogicTailPrimeEpochSwitchStripInverse
import Rule30.BobbinLogicTailPrimeEpochSwitchStripRoute

/-! A four-tick 10 instruction conditionally adds one pair of
cells to the active interval. It preserves the entire input in
either case. -/
namespace Rule30.WriteChain.Strip

def change : Port → Nat
  | .clear => 0
  | .high | .ready => 2

def shift : Port → Nat
  | .clear => 2
  | .high | .ready => 1

theorem Pair.action {w : Word} (h : Pair w true false) (m : normal w) :
    place w 4=shift (route w) ∧ (evolve w 4).length=w.length+change (route w) ∧
    rewind (evolve w 4) 4=w := by
  have e : place w 4=skip (evolve w 3) := by
    rw [place,h.delay4.before (show 3<4 by decide),Nat.zero_add]
  have p := width w 4
  have r := h.routed
  refine ⟨?_,?_,roundTrip m _⟩
  · cases k : route w <;> rw [k] at r
    · exact e.trans r.1
    · exact e.trans r.1
    · have b := cap (m.always 3)
      change 2≤skip (evolve w 3) at r
      exact e.trans (Nat.le_antisymm b r)
  cases k : route w <;> rw [k] at r
  · have b := r.1
    rw [change]
    omega
  · have b := r.1
    rw [change]
    omega
  have a := cap (m.always 3)
  change 2≤skip (evolve w 3) at r
  rw [change]
  omega

end Rule30.WriteChain.Strip
