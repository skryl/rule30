import Rule30.CompassGrowthCounterRacePairTagShiftScanEarlyInsert

/-!
The extended nine-site invariant preserves the command clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
namespace Early
open Queue.Flare (bit)
open Center.Reverse (word)

variable {s : Nat} {z : Row}

private def project (s v : Nat) : Row :=
  fun q => if q<6 then bit (Cancel.color s+(q-6)) else v.testBit (q-6).toNat

private theorem cases11 (s : Nat) (l : s<11) :
    ∀v : Fin 512,(Cancel.limit s).testBit v.val=true → pulse (project s v.val)=rhythm s := by
  rcases show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10
    by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem kept_clock (h : Cancel.Held z s) (l : s<11) : pulse z=rhythm s := by
  have e : word z 3 5=word (project s (word z 6 9)) 3 5 := by
    apply Center.words_equal
    intro j b
    rw [project]
    split
    · rename_i a;exact h.1 _ a
    rw [Center.word_bit _ _ (by omega),show (6:Int)+↑((3:Int)+↑j-6).toNat=3+↑j by omega]
  rw [pulse,e]
  exact cases11 s l ⟨word _ _ 9,Center.Reverse.short ..⟩ h.2

end Early

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
