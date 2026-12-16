import Rule30.QueueVetoBothTruth

/-! Two distinct queue-produced bits, one physical NOR receiver.
The mobile readings and all detector sites and ticks are common
across the four inputs. No changes are made on ordinary orbits. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable (a b i j : Bool)

theorem measurements :
    Pin.place date=337794 ∧ ↑A+shift=338322 ∧ ↑B+shift=339088 ∧ Pin.due date=686131 :=
  by decide +kernel

theorem layout : Base (row a b) 13 51 ∧ ∀k≥(337818:Int),row a b k=false := by
  constructor
  · have h := Pin.cover (Tidepool.input (feed a b)) date 6
    rw [←Tidepool.constructed _ opening] at h
    exact (Pin.ready date).exterior h (Nat.zero_le _)
  intro k h
  have l : (337802:Int)=origin := by decide
  have s := start a b (k-origin).toNat
  rw [Int.toNat_of_nonneg (by omega),show origin+(k-origin)=k by omega] at s
  rw [s,Nat.testBit_lt_two_pow]
  exact Nat.lt_of_lt_of_le (show data a b<2^16 by cases a <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The calibration has an incidental copy of the answer at a
different site. Both interventions leave this initial fact fixed. -/
theorem coincident : row a b 337807=answer a b := by
  have s := start a b 5
  rw [show origin+↑(5:Nat)=337807 by decide] at s
  rw [s]
  cases a <;> cases b <;> decide

theorem readTogether :
    run (row a b) 512 338322=a ∧ run (row a b) 1280 339088=b :=
  contacts a b

theorem independent :
    run (touch (row a b) 512 338322 i) 768 339088=b := by
  have h := (Packed.later a b i).trans (separate a b i)
  rw [pastA,←run_add,measurements.2.1,measurements.2.2.1] at h
  exact h

theorem logic :
    final (row a b) shift i j 337794=expected a b i j := by
  rw [←measurements.1,row,(linked _ i j).endBit,Packed.endBit,truth]

theorem causal :
    Verdict (movie (row a b) i j) (expected a b i j) 686131 := by
  have h := verdict (feed a b) i j
  rw [Packed.endBit,truth,measurements.2.2.2] at h
  exact h

theorem ordinary : Verdict (fun t => run (row a b) t 2) (answer a b) 686131 := by
  have h := causal a b false false
  rw [unedited,show expected a b false false=answer a b by cases a <;> cases b <;> rfl] at h
  exact h

theorem exactAlarm : Column.detects (row a b) ↔ Halts CTS.next CTS.halted (initial a b) :=
  (ordinary a b).detects.trans (halts a b).symm

theorem quiet (h : a=true ∨ b=true) (t : Nat) :
    run (row a b) t 2=Column.Heartbeat.high 0 t :=
  (ordinary a b).live (by cases a <;> cases b <;> simp_all [answer]) t

theorem first :
    Column.pair (row false false) 686130 ∧ ∀t<686130,¬Column.pair (row false false) t :=
  (ordinary false false).first rfl

theorem exactMovie :
    (∃t,Pin.Passage.pair (movie (row a b) i j) t) ↔
    Halts CTS.next CTS.halted (initial (a ^^ i) (b ^^ j)) :=
  (causal a b i j).detects.trans (halts _ _).symm

end Rule30.QueueVeto.Both
