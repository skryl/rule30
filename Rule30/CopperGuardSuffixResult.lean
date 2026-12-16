import Rule30.CopperGuardSuffixBounded

/-!
For either fixed compiler, an arbitrary (even noncomputable) gate that
authenticates the apparent empty launches on halting inputs alone
would yield a terminating decision procedure for two-counter halting.
Only two fixed natural numbers occur as advice.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open TrackSignal.Span (stride clock Walk Report Action)
open Queue.Binary (age)
open DoubleRelay.Bobbin
open TrackSignal (atRank table)
open TrackSignal.Span (picture)
open Queue.Flare.Focus.Path (live)

def binary (x : Job) := Track.Binary.word Universal.program
    (Track.Fixed.start (Universal.number x.p x.z))

def twin (x : Job) := Track.Twin.word Universal.program (Universal.initial x.p x.z)

theorem binary_compiles : Compiles Track.Fixed.P binary :=
  fun x => Track.Fixed.correct x.p x.z

theorem twin_compiles : Compiles Track.Twin.Fixed.P twin :=
  fun x => Track.Twin.Fixed.correct x.p x.z

variable (s : Sensor m) (g : Gate m)

theorem binary_sensor (h : Punctual Track.Fixed.P binary s) :
    Effective Track.Fixed.P binary m := search _ _ binary_compiles s h

theorem twin_sensor (h : Punctual Track.Twin.Fixed.P twin s) :
    Effective Track.Twin.Fixed.P twin m := search _ _ twin_compiles s h

theorem binary_gate (h : ∀ x : Job, x.halts →
    Authenticates g Track.Fixed.P (Track.Fixed.input x.p x.z)) :
    Effective Track.Fixed.P binary m :=
  authorize _ _ binary_compiles g (fun x t => h x ((binary_compiles x).mp t))

theorem twin_gate (h : ∀ x : Job, x.halts →
    Authenticates g Track.Twin.Fixed.P (Track.Twin.Fixed.seed x.p x.z)) :
    Effective Track.Twin.Fixed.P twin m :=
  authorize _ _ twin_compiles g (fun x t => h x ((twin_compiles x).mp t))

end Rule30.Copper.GuardSuffix
