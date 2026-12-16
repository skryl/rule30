import Rule30.QueueVetoDistinctTruth

/-! A moving read produces an interior receipt before a second
moving read. All three sites can be independently challenged.
Natural runs have one exact stationary test, at every tick. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable (a b i k j : Bool)

theorem delivered : film a b [first i] 1826 376133=(a ^^ i) :=
  (Packed.interior a b i).trans (handoff a b i)

theorem received : run (row a b) 1826 376133=a := by
  have h := delivered a b false
  rw [film,Series.natural _ _ _ (by simp [first]),Bool.xor_false] at h
  exact h

theorem stillDue : film a b [first i,relay k] 1927 377347=b :=
  (Packed.late a b i k).trans (separate a b i k)

theorem logic :
    film a b (shots i k j) 11723 375403=expected a b i k j := by
  rw [←measurements.2.1]
  refine (linked opening (feed a b) (shots i k j) (Nat.le_refl date)).endBit.trans ?_
  rw [Packed.endBit,truth]

def station (a b i k j : Bool) (t : Nat) := film a b (shots i k j) t 2

theorem causal : Verdict (station a b i k j) (expected a b i k j) 762526 := by
  have h := verdict opening (feed a b) (shots i k j) (by change 1936≤11723;decide)
  rw [Packed.endBit,truth,measurements.2.2.2.2.2] at h
  exact h

theorem ordinary : Verdict (fun t => run (row a b) t 2) (answer a b) 762526 := by
  have h := causal a b false false false
  have g : station a b false false false=fun t => run (row a b) t 2 := by
    funext t
    rw [station,natural]
  rw [g,show expected a b false false false=answer a b by cases a <;> cases b <;> rfl] at h
  exact h

theorem exactAlarm : Column.detects (row a b) ↔ Halts CTS.next CTS.halted (initial a b) :=
  (ordinary a b).detects.trans (Both.halts a b).symm

theorem quiet (h : a=true ∨ b=true) (t : Nat) :
    run (row a b) t 2=Column.Heartbeat.high 0 t :=
  (ordinary a b).live (by cases a <;> cases b <;> simp_all [answer]) t

theorem firstPair :
    Column.pair (row false false) 762525 ∧ ∀t<762525,¬Column.pair (row false false) t :=
  (ordinary false false).first rfl

theorem exactMovie :
    (∃t,Pin.Passage.pair (station a b i k j) t) ↔
    Halts CTS.next CTS.halted (initial (a ^^ i ^^ k) (b ^^ j)) :=
  (causal a b i k j).detects.trans (Both.halts _ _).symm

/-- An edit at the stationary receipt can compensate exactly for
an edit at the first head, even if the other head is also flipped. -/
theorem compensated :
    (∃t,Pin.Passage.pair (station a b i i j) t) ↔
    (∃t,Pin.Passage.pair (station a b false false j) t) := by
  rw [exactMovie,exactMovie]
  cases a <;> cases i <;> rfl

end Rule30.QueueVeto.Distinct
