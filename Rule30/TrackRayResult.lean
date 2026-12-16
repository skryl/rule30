import Rule30.TrackRayRun

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

/-- The all-time theorem still uses an external controller. Its entire
observation stream now consists of two-cell passages and their first
interruptions on this one physical orbit. -/
theorem fixed :
    (∃n T,Report Twin.Fixed.program (input p s) n T) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨n,_,g⟩
    exact (TrackPointer.fixed p s).mp ⟨n,delivered g⟩
  intro h
  obtain ⟨n,g⟩ := (TrackPointer.fixed p s).mpr h
  exact ⟨n,_,bounded (Nat.le_refl _) g⟩

theorem reports (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃n,Report Twin.Fixed.program (input p s) n (epoch (Twin.Fixed.seed p s)+2*n) ∧
      ∀k T,Report Twin.Fixed.program (input p s) k T → k=n := by
  obtain ⟨n,g⟩ := (TrackPointer.fixed p s).mpr h
  exact ⟨n,bounded (Nat.le_refl _) g,fun _ _ a => TrackPointer.sole (delivered a) g⟩

/-- The XOR contacts move unbounded distances west on a nonhalting
run. The raw observation at the end of each sweep gives the head
and its complement. No controller stop is reported. -/
theorem active (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    let u := Twin.Fixed.seed p s
    (∀n T,¬Report Twin.Fixed.program (input p s) n T) ∧
    ∀k,∃b v t,command Twin.Fixed.program u k=b::v ∧ k≤t ∧ k≤delay (3*k) ∧
      Test u (t+2^(3*k)) (3*k) b ∧ Test u (t+3*2^(3*k)) (3*k) (!b) := by
  dsimp only
  refine ⟨fun n T z => h ((fixed p s).mp ⟨n,T,z⟩),?_⟩
  intro k
  have v : command Twin.Fixed.program (Twin.Fixed.seed p s) k≠[] :=
    fun z => h ((Twin.Fixed.correct p s).mp ⟨k,z⟩)
  obtain ⟨b,w,f⟩ := List.exists_cons_of_ne_nil v
  obtain ⟨t,e,_,z⟩ := all f
  have := geometry (3*k)
  exact ⟨b,w,t,f,e,by omega,z⟩

end Rule30.TrackRay
