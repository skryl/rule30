import Rule30.CompassQueueFlareResendDrainVeto

/-! The two packet completions at 227 and 273 occur after the
empty source state. The first misses, and the second is caught. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Focus.Path (state)
open CTS (halted)
open Binary (age parse Move)

open Train (packet)
private def line (i : Nat) := decide (i≠1 ∧ i≠24)

private theorem verified : scan g line 0 25 (fuel false)=true := by decide +kernel

variable (n : Nat)

theorem started : opened (board n false) (site n) 2 :=
  (checked (ready n false) (top n false) verified 2 (by decide)).2.1

theorem flight :
    Port.firstDouble (board n false) (site n) 24 ∧
    Port.firstPulse (board n false) (site n) 273 ∧
    first (board n false) (304+26*n) ∧
    Column.Heartbeat.breaks (board n false) (303+26*n) := by
  have q := checked (ready n false) (top n false) verified
  refine nextData (k:=24) (rest n false) ?_ (by decide) (q 24 (by decide)).2.2 ?_
  · intro i l p
    have v := (q i (by omega)).2.1.symm.trans p.1
    rw [g,decide_eq_true (by omega)] at v;contradiction
  intro i l u p
  have v := (q i (by omega)).2.2.symm.trans p
  rw [line,decide_eq_true (by omega)] at v;contradiction

theorem pair : Column.initialPair (board n false) (302+26*n) := by
  rw [Column.time (ready n false),show 302+26*n+2=304+26*n by omega]
  exact (flight n).2.2.1

theorem shield : Rounds.Protected (run (board n true) 9) (n+1) 10 :=
  Rounds.closes (ready n true) (top n true) (by decide +kernel)

theorem silent : ¬rings (board n true) :=
  Rounds.silent (ready n true) (top n true) (by decide +kernel)

theorem absent (t : Nat) : ¬packet (run (board n true) t) (site n) := by
  by_cases e : t<9
  · have u : Train.trace (fun _ => false) 0 1 (fuel true)=true := by decide +kernel
    exact fun p => Bool.false_ne_true
      ((Train.complete (ready n true) (top n true) u t (by omega)).mp p)
  have v := Rounds.persist (shield n) (t+1-9)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact fun p => Train.protectedWord v (Train.zero p)

def schedule (i : Nat) := decide (i=226 ∨ i=272)

theorem packets (l : t<275) :
    packet (run (board n false) t) (site n) ↔ t=226 ∨ t=272 := by
  have e : Train.trace schedule 0 25 (fuel false)=true := by decide +kernel
  have v := Train.complete (ready n false) (top n false) e t l
  rwa [Nat.zero_add,schedule,decide_eq_true_eq] at v

theorem retry :
    packet (run (board n false) 226) (site n) ∧
    ¬Port.pulse (run (board n false) 227) (site n) ∧
    packet (run (board n false) 272) (site n) ∧
    Port.firstPulse (board n false) (site n) 273 ∧
    ∃ k≤303+26*n,Column.Heartbeat.breaks (board n false) k := by
  have a := (packets n (t:=226) (by decide)).mpr (.inl rfl)
  have b := (packets n (t:=272) (by decide)).mpr (.inr rfl)
  have p := (flight n).2.1
  exact ⟨a,p.2 _ (by decide),b,p,Train.receives (rest n false) (started n)
    (u:=226) (t:=272) (by decide) (by decide) a b (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
