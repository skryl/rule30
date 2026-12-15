import Rule30.CompassSealBounds
import Rule30.CompassBellExample

/-!
The original static date has a high bit but fails the new
comparison. The first accepted high consumes the generated one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Bell (four)

theorem generated :
    Alarm (run (Bell.input four [true]) 467966448417) ∧
      ∀ t<467966448417, ¬Alarm (run (Bell.input four [true]) t) := by
  rw [show 467966448417=date four [true] [true] [true] from by decide +kernel]
  refine earliest (by decide +kernel) ⟨rfl,rfl⟩ ?_
  intro i h g
  have : i=0 := by simpa using h
  subst i
  have f := congrArg Fin.val g.1
  exact Nat.zero_ne_one f

theorem static :
    run (Bell.input four [true]) 232138298145 (right 232138298145+3)=true ∧
    ¬Entry (run (Bell.input four [true]) 232138298145) := by
  refine ⟨Bell.generated.2,?_⟩
  have h := adjacent (p:=four) (u:=[]) (w:=[true]) (v:=[]) (b:=true) (empty.mpr rfl)
  exact h.2.2.2 _ (by decide +kernel) (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Seal
