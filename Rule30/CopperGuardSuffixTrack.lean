import Rule30.CopperGuardSuffixObserver
import Rule30.TrackSpanCounter
/-!
Both the original Queue installation and the newer Span installation
give suffix layouts for either of the two fixed Track compilers.
A sensor whose alarm agrees on just the compiled inputs would give
a finite-advice terminating test for all finite two-counter machines.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

open DoubleRelay.Bobbin
open Queue.Binary (age)

def queue (p : CTS.Program) : Layout where
  seed := (Queue.panel p).e.seed
  clock := Queue.stamp p
  code := Queue.code p
  prepared w := (Queue.encoded p w).trans (Queue.prepared p w)

def span (P : Word) : Layout where
  seed := (TrackSignal.Span.train P).seed
  clock w := TrackSignal.Span.stride P*age 0 w
  code := TrackSignal.Span.code P
  prepared := TrackSignal.Span.encoded P

abbrev Input := {n : Nat} → (Fin n → Two.Instr (Fin n)) → Two.Config (Fin n) → Word

variable (s : Sensor m) (L : Layout) (tape : Input)

def Replaces (r : Row → Prop) := ∀ {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
  alarm s L (tape p z) ↔ r (L.code.row (tape p z))

def Decides := ∃ zs : List (Entry m), zs.length≤m ∧
    ∀ {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
    Solves (trial s L (tape p z) zs) (Halts (Two.step p) (Two.stopped p) z)

theorem compiler (r : Row → Prop) (h : Replaces s L tape r)
    (v : ∀ {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
      r (L.code.row (tape p z)) ↔ Halts (Two.step p) (Two.stopped p) z) :
    Decides s L tape := by
  obtain ⟨zs,b,a⟩ := reduction s L
  refine ⟨zs,b,?_⟩
  intro n p z
  rw [←v p z,←h p z]
  exact a _

theorem fixedQueue (h : Replaces s (queue Track.Fixed.source) (@Track.Fixed.input) Track.Fixed.report) :
    Decides s (queue Track.Fixed.source) (@Track.Fixed.input) :=
  compiler _ _ _ _ h (fun p z => Track.Fixed.moving p z)

theorem twinQueue (h : Replaces s (queue Track.Twin.Fixed.program)
    (@Track.Twin.Fixed.seed) Track.Twin.Fixed.report) :
    Decides s (queue Track.Twin.Fixed.program) (@Track.Twin.Fixed.seed) :=
  compiler _ _ _ _ h (fun p z => Track.Twin.Fixed.moving p z)

theorem fixedSpan (h : Replaces s (span Track.Fixed.P)
    (@Track.Fixed.input) (TrackSignal.Span.Report Track.Fixed.P)) :
    Decides s (span Track.Fixed.P) (@Track.Fixed.input) :=
  compiler _ _ _ _ h (fun p z => TrackSignal.Span.fixed p z)

theorem twinSpan (h : Replaces s (span Track.Twin.Fixed.P)
    (@Track.Twin.Fixed.seed) (TrackSignal.Span.Report Track.Twin.Fixed.P)) :
    Decides s (span Track.Twin.Fixed.P) (@Track.Twin.Fixed.seed) :=
  compiler _ _ _ _ h (fun p z => TrackSignal.Span.twin p z)

end Rule30.Copper.GuardSuffix
