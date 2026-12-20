import Rule30.TrackSpoolSpindleWatchFourCompiler

/-!
Each of the sixteen Boolean functions has a single fixed-size outlet
back to a literal X byte. Its adjacent stock is ready for another
operation at the handoff, independently of the current pair.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four
open Ruler (frame)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
open Rule30.Forward (Gate value)
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option Elab.async false

def outlet (f : Gate) : Part :=
  let k := 0x157d40ea9801599f4305502a78cac0c8037ca0097820766300df9125a3e8a116e0d176437bd8026f8003561
  ⟨22,15,(k >>> (22*f.val))%2^22,by decide,Nat.mod_lt _ (by decide)⟩
def answer (f : Gate) (q : State) := value f (fst q) (snd q)

theorem releaseAll : ∀q : State,∀f : Gate,∀u : Fin 16,
    advance (2^22*(4096*u.val+word q)+(outlet f).code) 15%256=letter (answer f q) := by
  decide +kernel

variable {x : Row} {j : Int} {q : State} {ps : List Part} {f : Gate}

theorem send (h : Port x j q) (s : StripPlan.Ready x j (outlet f::ps)) :
    X (frame x 15) (j-22) (answer f q) ∧ StripPlan.Ready (frame x 15) (j-22) ps := by
  obtain ⟨u,v⟩ := Burst.room h (readout q).1 4
  have z := HiddenTile.Pace.join s.first v (outlet f).bound
  refine ⟨(steps z 15).trim (Nat.le_refl _) (releaseAll q f u),s.again ?_⟩
  intro i l
  change i+22<30 at l
  exact h.clear i (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four
