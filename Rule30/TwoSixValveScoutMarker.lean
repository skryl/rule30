import Rule30.TwoSixValveScoutResult

/-!
The stream processor can even run on the unmodified single marker
when the input key is supplied to its synchronizer. In this form
the input is wholly external to the orbit.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)

def marker : Board := ⟨Transit.Post.marker,0⟩

theorem calibrated : Calibrated marker := by
  refine ⟨⟨0,?_⟩,14,by decide,Transit.Post.edge⟩
  rw [Ray.bank,Ruler.origin]
  exact fun _ _ => rfl

theorem headed : Head marker := by
  refine ⟨0,?_⟩
  decide +kernel

theorem single {m : Nat} (p : Ray.Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ n u, Reach marker p c (n+1) u ∧ Output marker u true :=
  equivalent calibrated headed p c

end Rule30.Two.Six.Valve.Scout
