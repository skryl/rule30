import Rule30.TrackLyricWestPass

/-! At every genuine command opening the predetermined one-cell path
has exactly the same answer as the nine calibrated terminal probes.
No command index is used in the address calculation. The distinction
between genuine openings and arbitrary ticks remains essential. -/
namespace Rule30.TrackLyric.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1300

def board (P w : Word) := (Queue.code (Latch.table P)).row (Weave.input w)
def pulse (P w : Word) := bit (Latch.table P) (board P w)
def actual (P w : Word) := opening (Latch.table P) (Weave.input w)
def admitted (P w : Word) (t : Nat) := ∃k,actual P w k t

theorem large {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (w : List α) :
    1<(Latch.input a c w).length := by
  rw [Latch.input_length]
  have := (Latch.enlarge a).base
  omega

theorem cost (P w : Word) :
    Weave.cost (Latch.machine P).compile (false,w)=20*w.length := by
  have m : (Weave.middle (w.flatMap ((Latch.machine P).compile.write false))).length=
      12*w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.flatMap_cons,Weave.middle,List.flatMap_append,List.length_append,
        ←Weave.middle,←Weave.middle,ih,show
        (Weave.middle ((Latch.machine P).compile.write false b)).length=12 by cases b <;> rfl,
        List.length_cons]
      omega
  unfold Weave.cost Weave.stream
  dsimp only
  rw [m]
  omega

variable {P w : Word} {k t : Nat} {H : Prop}

theorem earliest (l : 1<w.length) (a : Latch.Sensor.event P w k t) : 20*w.length≤k := by
  obtain ⟨i,d,b⟩ := (Contact.sensorDate (Latch.machine P) w k).mp ⟨t,a⟩
  cases i with
  | zero =>
    have f : w=[false] := congrArg Prod.snd b
    rw [f] at l
    contradiction
  | succ i =>
    rw [d,Track.Timing.clock_succ,cost]
    exact Nat.le_add_right _ _

theorem targetDate (a : Latch.Sensor.event P w k t) :
    Queue.stamp (Latch.table P) (Weave.input w)+t=age (Latch.table P) k := by
  have e := (Contact.geometry (Latch.machine P) w a).2
  rw [Nat.pow_mul,show (2:Nat)^3=8 by decide] at e
  rw [age,period,target,Queue.stamp,Nat.add_right_comm,Nat.add_comm _ t]
  exact congrArg (·+1) e

theorem marked (l : 1<w.length) (a : Latch.Sensor.event P w k t) :
    rank (t/period (Latch.table P))=k ∧ pulse P w t=true := by
  have g : (Weave.input w).length≤k := by rw [Weave.length];have := earliest l a;omega
  obtain ⟨r,_,b⟩ := arrival g a.1 (targetDate a)
  exact ⟨r,b⟩

theorem command (l : 1<w.length) (o : actual P w k t) :
    pulse P w t=true ↔ Latch.Sensor.event P w k t := by
  constructor
  · intro h
    have r := (passed (p:=Latch.table P) (w:=Weave.input w) h).1
    have n : w≠[] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨c,d⟩ := unique o h (ample n o r)
    have g : Contact.Open (Latch.table P).size (Queue.data (Latch.table P)).length
        (board P w) k t := o
    exact ⟨by rw [c]; exact r.2.2,g,(Contact.Open.inspect (p:=Latch.table P) (w:=Weave.input w) o seed).mpr d⟩
  exact fun a => (marked l a).2

theorem known (l : 1<w.length) (h : admitted P w t) :
    pulse P w t=true ↔ ∃k,Latch.Sensor.event P w k t := by
  constructor
  · obtain ⟨k,o⟩ := h
    exact fun r => ⟨k,(command l o).mp r⟩
  rintro ⟨k,a⟩
  exact (marked l a).2

theorem detects (e : Latch.Emitter P w H) (l : 1<w.length) (cut : Nat) :
    (∃t,cut≤t ∧ admitted P w t ∧ pulse P w t=true) ↔ H := by
  constructor
  · rintro ⟨t,_,h,r⟩
    obtain ⟨k,a⟩ := (known l h).mp r
    exact e.moving.mp ⟨k,t,a⟩
  intro a
  obtain ⟨k,t,b,c,d⟩ := (e.repeated cut).mpr a
  exact ⟨t,by omega,⟨k,d.2.1⟩,(marked l d).2⟩

end Rule30.TrackLyric.West
