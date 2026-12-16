import Rule30.FlareInverterChainCommon
import Rule30.FlareBeamShield

/-! A finite checkpoint can certify a live branch forever. Its match
with a particular enormous Rule 30 orbit is a separate obligation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n d k : Nat}

def Witness (x : Row) (j : Int) :=
  Base x j 57 ∧ Center.Reverse.word x j 9=407

theorem Witness.lock (w : Witness x j) : Beam.Lock x (j+2) 1 := by
  rw [Beam.Lock,Int.add_sub_cancel]
  refine ⟨w.1,?_⟩
  rw [w.2]
  decide +kernel

theorem Witness.quiet (w : Witness x j) (l : 2≤j) (p : (57-j)%13=12) :
    ¬rings x := by
  rintro ⟨u,h⟩
  exact (w.lock.keep (by decide) u).1.quiet (by omega) (by omega) h

theorem Witness.still (w : Witness (run (install x y t i d) (t+d)) j)
    (l : 2≤j) (p : (57-j)%13=12) : ¬rings (install x y t i d) := by
  rintro ⟨u,h⟩
  by_cases e : u≤t+d
  · exact (quietBefore _ _ _ _ _ e).quiet (by decide) (by omega) h
  apply w.quiet l p
  exact ⟨u-(t+d),by rwa [←run_add,Nat.add_sub_of_le (by omega)]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
