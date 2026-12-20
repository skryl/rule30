import Rule30.TrackSpoolQuotientDelaySignal
import Rule30.LampStopOctaveMeterFineAlarm
import Rule30.LampStopOctaveMeterStreamCausal

/-!
Two physical consumers of the pulse. The first reports a zero sum at
one fixed detector on one possible date. The second presents the signed
register with an arbitrary nonnegative integer computed by the line.
It can then run a finite program of charges and sign comparisons.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open LampStop.Octave
open Meter (detector)
open HiddenTile.Restart (Past)

def invert : Code → Code
  | [] => []
  | (k,b)::v => (k,!b)::invert v

theorem flip (v : Code) :
    bound (invert v)=bound v ∧ sum (invert v)+sum v=bound v ∧
    (invert v).length=v.length := by
  induction v with
  | nil => decide
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [invert,bound,bound,sum,sum,List.length_cons,List.length_cons]
    cases b <;> simp <;> omega

theorem same (v : Code) :
    age (invert v)=age v ∧ width (pack (invert v))=width (pack v) := by
  obtain ⟨a,_,c⟩ := flip v
  have d : padding (invert v)=padding v := by
    rw [padding,padding,(metrics _).2.1,(metrics v).2.1,a,c]
  obtain ⟨_,w,e⟩ := dimensions (invert v)
  rw [a,c,d] at w e
  exact ⟨e.trans (dimensions v).2.2.symm,w.trans (dimensions v).2.1.symm⟩

def emptyBoard (v : Code) :=
  signal (Meter.Fine.plate (age v) .one) (Meter.Fine.port (age v)) (invert v)

theorem prepared (v : Code) : Meter.Fine.Ready (emptyBoard v) (age v) .one :=
  Meter.Fine.installed (left _ _ _)

theorem empty_alarm (v : Code) (n : Nat) :
    detector.fires (run (emptyBoard v) n) ↔ n=Meter.Fine.date (age v) ∧ sum v=0 := by
  have a := arrives (Meter.Fine.plate (age v) .one) (Meter.Fine.port (age v)) (invert v)
  obtain ⟨l,r,_⟩ := flip v
  have f := (same v).1
  rw [Meter.Fine.test (prepared v) a (90*sum v) (by
    rw [show HiddenFollow.Phase.Tally.mark .low=500 by rfl];omega) n]
  exact and_congr_right fun _ => ⟨fun h => by omega,fun e => ⟨by omega,rfl⟩⟩

theorem exterior (v : Code) :
    Past (emptyBoard v) (-519-4*↑(Meter.Fine.date (age v))) ∧
    ∀i,top (Meter.Fine.port (age v)) v+2521≤i → emptyBoard v i=false := by
  refine ⟨(prepared v).exterior,fun i l => right _ _ _ _ ?_⟩
  rw [top,(same v).2]
  exact l

namespace Carry
open Meter.Stream (Event)

def wait (v : Code) := List.replicate (age v/10489+1) (Event.work ⟨.hold,false⟩)
def jobs (v : Code) (u : List Event) := wait v++u
def receiver (v : Code) (u : List Event) := Meter.Stream.port (age v) (bound v) (jobs v u)
def board (v : Code) (u : List Event) :=
  signal (Meter.Stream.plate (age v) (bound v) (jobs v u)) (receiver v u) v

theorem enough (v : Code) (u : List Event) : age v≤4400+10489*(jobs v u).length := by
  rw [jobs,List.length_append,wait,List.length_replicate]
  omega

theorem active (v : Code) (u : List Event) :
    Meter.Stream.Active (board v u) (age v) (bound v) (sum v) true (jobs v u) := by
  exact ⟨Meter.Stream.installed (left _ _ _) (Meter.Stream.enough (enough v u)),fit v,
    .low,_,arrives _ _ _,by
      rw [Meter.Stream.base,show HiddenFollow.Phase.Tally.mark .low=500 by rfl];omega,rfl⟩

theorem neutral (n : Nat) (u : List Event) (N : Nat) :
    Meter.Stream.level true N (List.replicate n (.work ⟨.hold,false⟩)++u)=
      Meter.Stream.level true N u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,←ih]
    simp only [Meter.Stream.level,Meter.Stream.jobs,List.map_cons,Meter.change,
      show (Event.work ⟨.hold,false⟩).job.effect true=0 by rfl,
      show (Event.work ⟨.hold,false⟩).job.act.apply true=true by rfl,Int.zero_add]

theorem alarm (v : Code) (u : List Event) :
    detector.eventually (board v u) ↔ 0<Meter.Stream.level true (sum v) u := by
  rw [(active v u).alarm,jobs,wait,neutral]

theorem outside (v : Code) (u : List Event) :
    Past (board v u) (-519-4*↑(Meter.Stream.cutoff (age v) (bound v) (jobs v u))) ∧
    ∀i,top (receiver v u) v+2521≤i → board v u i=false :=
  ⟨(active v u).receiver.exterior,right _ _ _⟩

end Carry

end Rule30.TrackSpool.Quotient.Delay
