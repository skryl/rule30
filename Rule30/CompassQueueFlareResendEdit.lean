import Rule30.CompassQueueFlareResendPulse

/-! A diagnostic copy changes exactly the generated high. This
removes the second arrival. A later arrival is still possible. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

def edit (n : Nat) := Copy.flip (run (board n true) 98) (site n+113)
def restart (n : Nat) := run (edit n) 1

private def dg (_ : Nat) := false
private def dd (j : Nat) := decide (j≠39)
private def verify (z : Nat) :=
  (Rounds.cycle z%16==8) && scan dg dd 0 40 (Rounds.depart 10 113 z 1)

private theorem scanEdit : waits verify 8 (fuel true)=true := by decide +kernel

variable (n : Nat)

theorem edited (j : Nat) (e : j≤39) :
    sample (restart n) (site n) j false (decide (j≠39)) := by
  obtain ⟨z,q,b,c,_⟩ := Rounds.through (ready n true) (top n true) scanEdit
  rw [verify,Bool.and_eq_true,beq_iff_eq] at q
  have g := Rounds.rearmFlip (i:=10) (r:=1) (e:=113) b c q.1 (by decide) (by decide)
  have v := Rounds.track (i:=10) (e:=113) b c 1 (by decide) (by decide)
  have u := checked g v q.2 j (by omega)
  rw [←run_add,Nat.zero_add] at u
  exact u

theorem restored : Port.Rest (restart n) (site n) := (edited n 0 (by decide)).1

theorem cut : Port.firstDouble (restart n) (site n) 39 := by
  refine ⟨(edited n 39 (by decide)).2,?_⟩
  intro j hj p
  have a := (edited n j (by omega)).2.2.symm.trans p.2
  simp only [decide_eq_false_iff_not] at a
  omega

theorem later (t : Nat) (l : t≤438) :
    (arrival (run (restart n) t) (site n) ↔ t=438) ∧
    (Port.pulse (run (restart n) t) (site n) ↔ t=438) := by
  refine ⟨?_,pulse (restored n) (cut n) l⟩
  rw [arrived (restored n) (cut n) l,(edited n (t/11) (by omega)).2.2,
    decide_eq_false_iff_not]
  omega

theorem suppressed :
    ¬arrival (run (edit n) (504-98)) (site n) ∧
    Port.Rest (run (edit n) (506-98)) (site n) := by
  rw [show 504-98=1+405 from rfl,show 506-98=1+11*37 from rfl,run_add,run_add]
  exact ⟨fun p => absurd ((later n 405 (by decide)).1.mp p) (by decide),
    (edited n 37 (by decide)).1⟩

theorem postponed : first (restart n) (469+26*n) :=
  ((restored n).delay _).mpr ⟨438,(restored n).start (j:=39) (cut n),rfl⟩

theorem postponedPair : Column.initialPair (restart n) (467+26*n) := by
  rw [Column.time (restored n).ready.armed,show 467+26*n+2=469+26*n by omega]
  exact postponed n

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
