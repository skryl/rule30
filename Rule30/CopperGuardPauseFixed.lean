import Rule30.CopperGuardPauseAdvice

/-!
Even supplying actual motion holds as a separate bit does not
allow a finite machine to reproduce the Rail cofinal decision
on the fixed compiler, or give an exact first report there.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

open DoubleRelay.Bobbin.Track.Fixed (source input)
open GuardRail (Reports truth sticky)

variable {m : Nat} (d : SensorBox m) (r : Nat)

def Decision := ∃a : Answers m,Sized a ∧
  ∀{n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
    Solves (solve source d r a (input p z)) (Halts (Two.step p) (Two.stopped p) z)

theorem cofinal (q : Radius d r)
    (e : ∀{n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
      Often d.yes (runBox source d (input p z)) ↔ Reports (input p z)) : Decision d r := by
  obtain ⟨a,l,h⟩ := reduction source d q
  refine ⟨a,l,?_⟩
  intro n p z
  rw [←truth p z,←e p z]
  exact h _

theorem once (q : Radius d r)
    (latch : ∀v t,d.yes (runBox source d v t)=true → d.yes (runBox source d v (t+1))=true)
    (e : ∀{n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
      (∃t,d.yes (runBox source d (input p z) t)=true) ↔ Reports (input p z)) :
    Decision d r :=
  cofinal _ _ q (fun p z => (sticky (latch _)).trans (e p z))

end Rule30.Copper.GuardPause
