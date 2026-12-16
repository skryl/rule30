import Rule30.FlareBobbinSinglePulse
import Rule30.CompassQueueFlareResendTrainQuiet

/-! Complete packet train on the upper receiver, including four misses followed by a catch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s y : Memory} {k i j t n : Nat}

open ForwardLoom.Bobbin.Fifo (load)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Ruler (frame)

open Resend.Train (trace complete)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

variable (n : Nat)

theorem absent (t : Nat) : ¬packet (run (u n true) t) (site (n+1)) := by
  by_cases e : t<9
  · have q : trace (fun _ => false) 0 1 (high true)=true := by decide +kernel
    exact fun p => Bool.false_ne_true ((Resend.Train.complete (ready n true) (highTop n true) q t (by omega)).mp p)
  have v := Rounds.persist (shield n) (t+1-9)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact fun p => Resend.Train.protectedWord v (Resend.Train.zero p)

def schedule (i : Nat) := decide (i=325 ∨ i=446 ∨ i=1051 ∨ i=1106 ∨ i=1262)

private theorem checked : trace schedule 0 115 (high false)=true := by decide +kernel

theorem packets (l : t<1265) :
    packet (run (u n false) t) (site (n+1)) ↔ t=325 ∨ t=446 ∨ t=1051 ∨ t=1106 ∨ t=1262 := by
  have v := Resend.Train.complete (ready n false) (highTop n false) checked t l
  rwa [Nat.zero_add,schedule,decide_eq_true_eq] at v

theorem afterEmpty (p : packet (run (u n false) t) (site (n+1))) :
    265<29+t := by
  by_cases l : t<1265
  · rw [packets n l] at p;omega
  omega

theorem sent (l : t≤1262) (p : packet (run (u n false) t) (site (n+1))) :
    (t+1)%11=7 ∧ ¬Port.pulse (run (u n false) (t+1)) (site (n+1)) ∨
    t=1262 ∧ (t+1)%11=9 ∧ Port.firstPulse (u n false) (site (n+1)) (t+1) := by
  have f := (flight n).2.1
  by_cases w : t=1262
  · subst t;exact .inr ⟨rfl,by decide,f⟩
  rw [packets n (by omega)] at p
  exact .inl ⟨by omega,f.2 _ (by omega)⟩

theorem pair :
    ∃ i≤1262+31+26*(n+1),Column.Heartbeat.breaks (u n false) i := by
  have p := (packets n (t:=1106) (by decide)).mpr (by omega)
  have q := (packets n (t:=1262) (by decide)).mpr (by omega)
  exact Resend.Train.receives (highRest n false) (track n (i:=0) (by decide)).2.1
    (by decide) (by decide) p q (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
