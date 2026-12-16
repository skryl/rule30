import Rule30.CompassQueueFlareDriftCrossFoldStorage

/-! The two real cells encode the phase and remaining generated one. Flipping just the phase is a physical reversal, including the entire quiet continuation and every preceding detector tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Rule30.CyclicScan

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

def sizeOfBank (k : Nat) (u v : Word) :=
  Hub.count 0 (bank k u).length (Hub.Parity.board v)
def ends (k : Nat) (u v : Word) :=
  (Hub.Parity.board v).startAt (start k u)
def pin (k : Nat) (u v : Word) :=
  Hub.east (sizeOfBank k u v) (Hub.Parity.board v).rounds
def changed (k : Nat) (u v : Word) :=
  CyclicScan.Duet.change (run (row k u v) (ends k u v)) (pin k u v) true
def path (k : Nat) (u v : Word) :=
  Meter.splice (run (row k u v)) (ends k u v) (changed k u v)

theorem ready (k : Nat) (u v : Word) (e : accepts u) :
    Hub.Entry (run (row k u v) (ends k u v)) (pin k u v)
      (Hub.ground (sizeOfBank k u v) false (Hub.Parity.board v).rounds) (phase (u++v)) := by
  have h := Hub.powered 0 (Hub.Parity.board v) false (bank k u)
  rw [contact,e] at h
  rw [installed,phase,CyclicScan.Duet.fold.append]
  exact h

theorem singleton (k : Nat) (u v : Word) (e : accepts u) :
    let x := run (row k u v) (ends k u v)
    let j := pin k u v
    x j=phase (u++v) ∧ x (j-7)=true ∧
    Scan.source (tape k (u++v)) (endAt k (u++v))=cfg (x j) [x (j-7)] := by
  have f := ready k u v e
  have z : run (row k u v) (ends k u v) (pin k u v-7)=true := by
    let j := pin k u v
    rw [f.1 _ (by omega),Hub.ground,Hub.plate]
    change Hub.shell j _ (j-7)=true
    rw [Hub.shell,if_neg (by omega),show j-7-(j-8)=1 by omega];rfl
  dsimp only
  refine ⟨f.2.2,z,?_⟩
  rw [z,f.2.2]
  exact (reduced k (u++v)).1

theorem reversed (k : Nat) (u v : Word) (e : accepts u) :
    let y := path k u v
    ((∃ t,Meter.alarm y t) ↔ ¬empty (tape k (u++v))) ∧
    (∀ t,CyclicScan.Canal.first y t ↔ ¬empty (tape k (u++v)) ∧ t=date k u v) ∧
    (empty (tape k (u++v)) → Meter.Active y) := by
  have f := CyclicScan.Duet.change.apply (ready k u v e) true
  unfold pin at f
  have h := Hub.Entry.finish f (by rw [Hub.contact,Hub.reserve])
  rw [Hub.contact] at h
  have q := Hub.report 0 (Hub.Parity.board v) false (bank k u)
  rw [←installed] at q
  have z := (q.amend (a:=ends k u v) (k:=Hub.duration (Hub.Parity.board v).rounds)
    rfl h).detector
  have g : (false=true ∨ (!(Hub.fold (Hub.Parity.board v).rounds
      (phase (u++v) ^^ true)))=false) ↔ ¬empty (tape k (u++v)) := by
    rw [stops,show (Hub.Parity.board v).rounds=[(.nor,false)] by rfl]
    cases phase (u++v) <;> decide
  exact ⟨z.1.trans g,fun t => (z.2.1 t).trans (and_congr g Iff.rfl),
    fun b => z.2.2.2 (fun r => g.mp r b)⟩

theorem allWords (k : Nat) (a : Bool) (v : Word) :
    (∃t,Meter.alarm (run ((code k 1).row (tape k (a::v)))) t) ↔ empty (tape k (a::v)) :=
  (marked k [a] v (by cases a <;> rfl)).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
