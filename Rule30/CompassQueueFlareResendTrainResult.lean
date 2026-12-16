import Rule30.CompassQueueFlareResendTrainQuiet

/-! Four identical six-cell signatures miss. The fifth lands. The
first clock break follows by the phase theorem or by direct timing. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

private def line (i : Nat) := decide (i≠1 ∧ i≠28)

private theorem verified : scan g line 0 29 (fuel true)=true := by decide +kernel

variable (n : Nat)

theorem started : opened (board n true) (site n) 2 :=
  (checked (ready n true) (top n true) verified 2 (by decide)).2.1

theorem flight :
    Port.firstDouble (board n true) (site n) 28 ∧
    Port.firstPulse (board n true) (site n) 317 ∧
    first (board n true) (348+26*n) ∧
    Column.Heartbeat.breaks (board n true) (347+26*n) := by
  have q := checked (ready n true) (top n true) verified
  refine nextData (k:=28) (rest n true) ?_ (by decide) (q 28 (by decide)).2.2 ?_
  · intro i l p
    have v := (q i (by omega)).2.1.symm.trans p.1
    rw [g,decide_eq_true (by omega)] at v;contradiction
  intro i l u p
  have v := (q i (by omega)).2.2.symm.trans p
  rw [line,decide_eq_true (by omega)] at v;contradiction

theorem pair : Column.initialPair (board n true) (346+26*n) := by
  rw [Column.time (ready n true),show 346+26*n+2=348+26*n by omega]
  exact (flight n).2.2.1

theorem attempts (l : t<317) :
    (packet (run (board n true) t) (site n) ∧
      ¬Port.pulse (run (board n true) (t+1)) (site n) ↔ four t=true) ∧
    (Port.pulse (run (board n true) (t+1)) (site n) ↔ t=316) := by
  have r := pulse (rest n true) (flight n).1 (show t+1≤11*28+9 by omega)
  rw [ordinary n (by omega),r,five,four,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem filtered (b : Bool) : (∃ t,packet (run (board n b) t) (site n)) ↔
    Column.detects (board n b) := by
  cases b
  · rw [Column.equivalence (ready n false)]
    exact iff_of_false (by rintro ⟨t,p⟩;exact absent n t p) (quiet n)
  rw [Column.equivalence (ready n true)]
  exact iff_of_true ⟨83,(ordinary n (by decide)).mpr (by decide)⟩ (flight n).2.2.1.rings

theorem fromPackets :
    ∃ k≤347+26*n,Column.Heartbeat.breaks (board n true) k :=
  receives (rest n true) (started n) (u:=127) (t:=316) (by decide) (by decide)
    ((ordinary n (by decide)).mpr (by decide))
    ((ordinary n (by decide)).mpr (by decide)) (by decide)

theorem earlyDelay : first (early n) (640+26*n) := by
  have e := Rounds.afterFlip (m:=2) (i:=5) (r:=6) (e:=45) (k:=55)
    (ready n true) (top n true) (by decide +kernel) (by decide) (by decide)
  rw [show 6+(11*55+11+flightTime n)=640+26*n by unfold flightTime;omega] at e
  exact e

theorem lateDelay : first (late n) (406+26*n) := by
  have e := Rounds.afterFlip (m:=5) (i:=8) (r:=3) (e:=80) (k:=34)
    (ready n true) (top n true) (by decide +kernel) (by decide) (by decide)
  rw [show 3+(11*34+11+flightTime n)=406+26*n by unfold flightTime;omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
