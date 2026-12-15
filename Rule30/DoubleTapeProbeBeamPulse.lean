import Rule30.DoubleTapeProbeBeam

/-! Once the tap is located, a four-bit clock phase and a run of
zeros on this one ray suffice to test the entire register. Only
the duration of the test grows with distance. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

open Ruler

def signal (t d i : Nat) := frame (start t).cells i (ray d)

def pulse (r d : Nat) (f : Nat → Bool) :=
  decide (r%16=0) && zeros f (d/2)

theorem signal.run (t d i : Nat) :
    signal t d i=run (init true).cells (256*t+i) (ray d+↑(256*t+i)) := by
  rw [signal,start,advance]
  exact congrFun (Ruler.add _ (256*t) i).symm _

theorem signal.later (t d v i : Nat) :
    signal t d (256*v+i)=signal (t+v) d i := by
  rw [signal,signal,start,start,advance.add,add]
  rfl

theorem pulse.correct (t k : Nat) :
    pulse t (address k) (signal t (address k))=test (start t) (k+1) := by
  let d := address k
  have a : Origin (start t) := ⟨_,rfl⟩
  have all := blank a k
  have one := blank a 0
  rw [address.stable] at all one
  have e : test (start t) 1=true ↔ t%16=0 := phase _ _
  apply Bool.eq_iff_iff.mpr
  rw [pulse,Bool.and_eq_true,decide_eq_true_eq,zeros.correct]
  change (t%16=0 ∧ (∀ i≤d/2, frame (start t).cells i (ray d)=false)) ↔ _
  rw [streak]
  constructor
  · rintro ⟨p,h⟩
    have b := one.mp (e.mpr p)
    refine all.mpr ⟨b.1,fun i l => ?_⟩
    by_cases u : i=0
    · rw [u];exact b.2 _ (Nat.zero_le _)
    change i≤d at l
    have j := h (d-i) (by omega)
    rw [show ray d+↑(d-i : Nat)=ray i by unfold ray;omega] at j
    exact j
  intro h
  have g := (all.mp h).2
  refine ⟨e.mp (narrow (by omega) h),fun i l => ?_⟩
  rw [show ray d+↑i=ray (d-i) by unfold ray;omega]
  exact g _ (Nat.sub_le ..)

theorem pulse.local {r d : Nat} {f g : Nat → Bool}
    (e : ∀ i≤d/2, f i=g i) : pulse r d f=pulse r d g := by
  apply Bool.eq_iff_iff.mpr
  simp only [pulse,Bool.and_eq_true,zeros.correct]
  exact and_congr_right (fun _ => forall_congr' fun i =>
    forall_congr' fun l => by rw [e i l])

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
