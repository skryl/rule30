import Rule30.DoubleRelayBobbinTrackForgetLeast

/-! An arbitrary initial part of the recording can be lost. Recover the exact current answer from the remaining suffix. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Forget
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Origin (core Stream)
open Locator (log Paired extent choices westSpan present Samples tape)
set_option Elab.async false

def read (p : CTS.Program) (r : Samples) : Option (Word × Nat) :=
  (least (core p) (Origin.signal r) (r.length-1)).map fun z => (Origin.decode p z.1,z.2)

def alarm (p : CTS.Program) (r : Samples) :=
  match read p r with
  | none => false
  | some (w,s) => Locator.verify p w (s+(r.length-1))

variable {p : CTS.Program} {w : Word} {s B d : Nat}

theorem complete (l : westSpan p w s≤B)
    (h : 2*Clock.bound (Queue.stamp p w)≤westSpan p w s+B) :
    read p (tape p w s B)=some (w,s) := by
  rw [read,Locator.length,Nat.add_sub_cancel,window _ (Locator.prefixEq p w s B),
    measured (Locator.rooted p) l h]
  simp only [Option.map,Origin.recovered]

theorem drop (l : d≤B) :
    (tape p w s B).drop d=tape p w (s+d) (B-d) := by
  apply List.ext_getElem
  · rw [List.length_drop,Locator.length,Locator.length]
    omega
  intro i u v
  rw [List.getElem_drop]
  simp only [Locator.tape,Origin.clip,List.getElem_ofFn,Origin.record,←run_add,Nat.add_assoc]

/-- The bound on the seed clock depends on the *end* of the
recording alone. Changing how much is dropped only affects coverage
of the westernmost one. -/
theorem crop (l : westSpan p w s+2*d≤B)
    (h : 2*Clock.bound (Queue.stamp p w)≤westSpan p w s+B) :
    read p ((tape p w s B).drop d)=some (w,s+d) := by
  have e : westSpan p w (s+d)=westSpan p w s+d := by
    unfold Locator.westSpan Locator.extent
    omega
  rw [drop (by omega)]
  exact complete (by rw [e];omega) (by rw [e];omega)

theorem now (q : p.size=8) (l : westSpan p w s+2*d≤B)
    (h : 2*Clock.bound (Queue.stamp p w)≤westSpan p w s+B) :
    alarm p ((tape p w s B).drop d)=true ↔ present p w (s+B) := by
  rw [alarm,crop l h,List.length_drop,Locator.length]
  dsimp only
  rw [show s+d+(B+1-d-1)=s+B by omega]
  exact Locator.checked q

end Rule30.DoubleRelay.Bobbin.Track.Forget
