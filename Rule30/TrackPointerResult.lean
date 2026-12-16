import Rule30.TrackPointerFinish

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

theorem sole {u : Word} {P : CTS.Program} {t s : Nat}
    (a : Ack P (encode u) t) (b : Ack P (encode u) s) : t=s :=
  ((test (installed u)).mp a).unique ((test (installed u)).mp b)

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

/-- The same blank-tailed input used by TrackNeedle.
All displacement and reflection take place in an external controller. -/
theorem fixed :
    (∃n,Ack Twin.Fixed.program (input p s) n) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (iff_halts (nonempty p s) _).trans (Twin.Fixed.correct p s)

/-- The unique finite report is later than every completed write. -/
theorem reports (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃n,(∀t,Ack Twin.Fixed.program (input p s) t ↔ t=n) ∧
      ∀q,Stream (input p s) q → ∀a b x,Send Twin.Fixed.program q a b x → b<n := by
  obtain ⟨n,z⟩ := (fixed p s).mpr h
  refine ⟨n,fun _ => ⟨fun a => sole a z,by rintro rfl;exact z⟩,?_⟩
  intro q e a b x j
  exact j.before ((test e).mp z)

/-- The source never halts. Even though the stop port stays quiet,
the timer is actually used at arbitrarily late times and distances. -/
theorem recurrent (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    (∀n,¬Ack Twin.Fixed.program (input p s) n) ∧
    ∀q,Stream (input p s) q → ∀N,∃a b x,
      N≤a ∧ epoch (Twin.Fixed.seed p s)+a<x ∧ a+4*x<b ∧
        Send Twin.Fixed.program q a b x := by
  refine ⟨fun n g => h ((fixed p s).mp ⟨n,g⟩),?_⟩
  intro q e N
  rw [identifiable (Twin.Fixed.seed p s) e]
  exact repeats (nonempty p s) (fun g => h ((Twin.Fixed.correct p s).mp g)) N

end Rule30.TrackPointer
