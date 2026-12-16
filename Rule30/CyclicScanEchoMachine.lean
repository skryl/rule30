import Rule30.CyclicScanEchoRounds

/-! Two all-tick receivers for every depth and every source word.
The prefix of empty records changes neither the source word being
read nor its verdict. Both encoders use the same padded scan hardware. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

open CyclicBank (beginTape Stops)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

def pad (v : List Bool) : Nat → List Bool
  | 0 => v
  | d+1 => false::false::pad v d
def input (k : Nat) (v : List Bool) := pad v (k*(encode v).length)
def padded (e : Encoding) (k : Nat) : Encoding :=
  {e with start := fun v => e.start (input k v), data := fun v => e.data (input k v)}
def code (k : Nat) := padded CyclicScan.code k
def meter (r k : Nat) := padded (CyclicScan.Canal.code r) k
def n (k m : Nat) := k*m+m
def width (k : Nat) (v : List Bool) := n k (encode v).length

variable (k : Nat) (v : List Bool)

theorem padded.row (e : Encoding) : (padded e k).row v=e.row (input k v) := rfl

theorem pad.parsed (d : Nat) : encode (pad v d)=install d (encode v) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (false,false)::encode (pad v d)=_
    rw [ih,install,install,List.replicate_succ];rfl

theorem parse : encode (input k v)=install (k*(encode v).length) (encode v) :=
  pad.parsed _ _

theorem length : (encode (input k v)).length=width k v := by rw [parse,install.size];rfl

theorem halts : Stops (beginTape (input k v)) ↔ Stops (beginTape v) := by
  rw [stops,stops,parse,install.count]

theorem chain : Sequence v (run ((code k).row v)) (-2) k := by
  rw [code,padded.row,CyclicScan.encoded,parse]
  exact (simple _).ready.sequence

theorem correct : (∃ t, Column.seen ((code k).row v) t) ↔ Stops (beginTape v) := by
  rw [code,padded.row,←Column.correct]
  exact halts k v

theorem spatial (t : Nat) :
    Balance.firstAt ((code k).row v) t ↔ Stops (beginTape v) ∧ t=report (width k v) := by
  rw [code,padded.row,firstReport,halts,length]

theorem temporal (t : Nat) :
    Column.firstAt ((code k).row v) t ↔ Stops (beginTape v) ∧ t=report (width k v)+42 := by
  rw [code,padded.row,Column.firstDate,halts,length]

theorem metered (r : Nat) :
    Sequence v (run ((meter r k).row v)) (Choice.headAt r (width k v)) k := by
  rw [meter,padded.row,CyclicScan.Canal.encoded,CyclicScan.Canal.seed,parse,←length,parse]
  exact (canal _ r false).ready.sequence

theorem detector (r : Nat) :
    (∃ t, Meter.alarm (run ((meter r k).row v)) t) ↔ Stops (beginTape v) := by
  rw [meter,padded.row]
  exact (CyclicScan.Canal.correct r _).trans (halts k v)

theorem meterDate (r t : Nat) :
    CyclicScan.Canal.first (run ((meter r k).row v)) t ↔
      Stops (beginTape v) ∧ t=CyclicScan.Canal.date r (width k v) := by
  rw [meter,padded.row]
  have h := CyclicScan.Canal.exactDate r (input k v) t
  rw [halts,length] at h
  exact h

end Rule30.CyclicScan.Echo
