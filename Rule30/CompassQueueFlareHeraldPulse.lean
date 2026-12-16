import Rule30.CompassQueueFlareHerald

/-! The same launch that writes a flag disarms the stationary clock
after an initial miss, seven rejected signatures and an eighth catch.
The single-cell control stays silent at all times. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
open Resend.Train (packet)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

variable (n : Nat)


theorem absent (t : Nat) : ¬packet (run (board n false) t) (site n) := by
  by_cases e : t<9
  · have u : Resend.Train.trace (fun _ => false) 0 1 (fuel false)=true := by decide +kernel
    exact fun p => Bool.false_ne_true ((Resend.Train.complete (Coupler.FlareMark.ready n false)
      (Coupler.FlareMark.top n false) u t (by omega)).mp p)
  have g := Rounds.closes (Coupler.FlareMark.ready n false) (Coupler.FlareMark.top n false) (by decide +kernel)
  have v := Rounds.persist g (t+1-9)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact fun p => Resend.Train.protectedWord v (Resend.Train.zero p)

def seven (t : Nat) := decide (t=83 ∨ t=677 ∨ t=754 ∨ t=985 ∨ t=1040 ∨ t=1084 ∨ t=1150)
def eight (t : Nat) := seven t || decide (t=1229)

private theorem trace : Resend.Train.trace eight 0 112 (fuel true)=true := by decide +kernel

theorem attempts (t : Nat) (l : t<1230) :
    (packet (run (board n true) t) (site n) ↔ eight t=true) ∧
    (Port.pulse (run (board n true) (t+1)) (site n) ↔ t=1229) := by
  have u := Resend.Train.complete (Coupler.FlareMark.ready n true) (Coupler.FlareMark.top n true) trace t (by omega)
  rw [Nat.zero_add] at u
  refine ⟨u,?_⟩
  rw [(Coupler.FlareMark.contacts n (t+1) (by omega)).2]
  omega

theorem alarms (b : Bool) :
    ((∃ t,packet (run (board n b) t) (site n)) ↔ Tower.Sentry.Canal.Refrain.marked b) ∧
    (Column.detects (board n b) ↔ Tower.Sentry.Canal.Refrain.marked b) := by
  rw [Tower.Sentry.Canal.Refrain.mark,Column.equivalence (Coupler.FlareMark.ready n b)]
  cases b
  · exact ⟨iff_of_false (by rintro ⟨t,p⟩;exact absent n t p) (by decide),
      iff_of_false (Coupler.FlareMark.silent n) (by decide)⟩
  exact ⟨iff_of_true ⟨83,(attempts n 83 (by decide)).1.mpr (by decide)⟩ rfl,
    iff_of_true (Coupler.FlareMark.spatial n).rings rfl⟩

theorem delayed :
    first (Copy.flip (run (board n true) 1206) (site n+10)) (1034+26*n) := by
  have e := Rounds.afterFlip (m:=109) (i:=7) (r:=4) (e:=10) (k:=91)
    (Coupler.FlareMark.ready n true) (Coupler.FlareMark.top n true) (by decide +kernel) (by decide) (by decide)
  rw [show 4+(11*91+11+flightTime n)=1034+26*n by unfold flightTime;omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
