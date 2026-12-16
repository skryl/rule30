import Rule30.FlareBobbinElevenPulse

/-! Through the catch, the receiver gets ten phase-seven copies and one phase-nine copy. All begin after exhaustion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Resend.Rise (Chain sealedAt Neutral)
open Ruler (frame)
open Fast (Clock Top)
variable {k j : Nat}

open Resend.Train (trace complete)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

variable (n : Nat)

theorem shield : Rounds.Protected (run (upper n 1 17) 9) (n+2) 10 := by
  rw [upper,←run_add]
  exact shielded n 1 17 (by
    rw [classified]
    decide +kernel)

theorem absent (t : Nat) : ¬packet (run (upper n 1 17) t) (site (n+1)) := by
  by_cases e : t<9
  · have q : trace (fun _ => false) 0 1 (high 1 17)=true := by decide +kernel
    exact fun p => Bool.false_ne_true ((Resend.Train.complete ((rest n 1 17).ready.armed) (highTop n 1 17) q t (by omega)).mp p)
  have v := Rounds.persist (shield n) (t+1-9)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact fun p => Resend.Train.protectedWord v (Resend.Train.zero p)

def schedule (i : Nat) := decide (
      i=325 ∨ i=369 ∨ i=413 ∨ i=490 ∨ i=622 ∨ i=853 ∨ i=919 ∨ i=974 ∨ i=1018 ∨ i=1106 ∨ i=1262)

private theorem checked : trace schedule 0 115 (high 1 11)=true := by decide +kernel

theorem packets (l : t<1265) :
    packet (run (upper n 1 11) t) (site (n+1)) ↔
      t=325 ∨ t=369 ∨ t=413 ∨ t=490 ∨ t=622 ∨ t=853 ∨ t=919 ∨ t=974 ∨ t=1018 ∨ t=1106 ∨ t=1262 := by
  have v := Resend.Train.complete ((rest n 1 11).ready.armed) (highTop n 1 11) checked t l
  rwa [Nat.zero_add,schedule,decide_eq_true_eq] at v

theorem afterEmpty (p : packet (run (upper n 1 11) t) (site (n+1))) :
    265<29+t := by
  by_cases l : t<1265
  · rw [packets n l] at p;omega
  omega

theorem sent (l : t≤1262) (p : packet (run (upper n 1 11) t) (site (n+1))) :
    (t+1)%11=7 ∧ ¬Port.pulse (run (upper n 1 11) (t+1)) (site (n+1)) ∨
    t=1262 ∧ (t+1)%11=9 ∧ Port.firstPulse (upper n 1 11) (site (n+1)) (t+1) := by
  have f := (flight n).2.2
  by_cases w : t=1262
  · subst t;exact .inr ⟨rfl,by decide,f⟩
  rw [packets n (by omega)] at p
  exact .inl ⟨by omega,f.2 _ (by omega)⟩

theorem retry :
    ForwardLoom.Bobbin.Machine.retry (board n 1 11) n := by
  have p := (packets n (t:=1106) (by decide)).mpr (by omega)
  have q := (packets n (t:=1262) (by decide)).mpr (by omega)
  rw [upper,←run_add] at p q
  exact ⟨1,29,1,1135,1291,chain n 1 11,(flight n).1,by decide,by decide,p,q,by decide⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven
