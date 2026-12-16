import Rule30.DoubleRelayBobbinTrackLatchBellCalibrate
import Rule30.TrackOriginMeter

/-! High-only pulses from the literal, orbit-separated installation.
The monitor reads no input length and receives no signal at low
commands. The external Walker that locates the cells still uses the
source length and an unbounded clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.B75
set_option Elab.async false

def listen (u : Nat → Bool) : Nat → Nat
  | 0 => seek u 0 13
  | i+1 => seek u (listen u i+1) 13

theorem listens (P v : Word) : listen (raw P v)=indices P v 0 := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [listen,ih];rfl

def literal (P v : Word) (i : Nat) :=
  let p := table P
  let w := Weave.input v
  run ((TrackOrigin.literal p).row w) (TrackOrigin.dates p w i)
    (TrackOrigin.site p w.length (TrackOrigin.source p w) i+↑(TrackOrigin.age p w))

def pulses (P v : Word) (i : Nat) :=
  524287 + TrackOrigin.dates (table P) (Weave.input v) (listen (literal P v) i)

variable {P v : Word} {H : Prop} {x : Row}

theorem equal (h : Emitter P v H) : literal P v=raw P v := by
  funext i
  have e : line (table P) (Weave.input v) i≠[] := h.ongoing i
  exact (TrackOrigin.genuine e).trans (ForwardLoom.Spur.Walker.true_bit _ _ _ e).symm

theorem reading (h : Emitter P v H) :
    Honest P v (listen (literal P v)) ∧ First P v 0 (listen (literal P v) 0) := by
  rw [equal h,listens]
  exact ⟨honest h 0,(selects h 0).1⟩

theorem dilation (h : Emitter P v H) :
    pulses P v = fun k =>
      524287+TrackOrigin.age (table P) (Weave.input v) +
        2^((Weave.input v).length+1)*dates P v false (listen (literal P v)) k := by
  funext k
  have e : line (table P) (Weave.input v) (listen (literal P v) k)≠[] := h.ongoing _
  rw [pulses,TrackOrigin.date e,←Nat.add_assoc];rfl

theorem follows (t : Tuned P) (h : Emitter P v H) (g : Lead v)
    (a : Meter.Schedule (pulses P v)) (y : Meter.Ready x (Meter.slot 0)) :
    adjust (output x (pulses P v))=digit (dates P v false (listen (literal P v))) := by
  rw [show output x (pulses P v)=digit (pulses P v) from funext (meter a y),dilation h]
  exact automatic t h g (reading h).1 (reading h).2 false _ _

theorem subset {D r : Nat → Nat} (s : Meter.Schedule D) (e : Honest P v r) :
    Meter.Schedule (fun k => D (r k)) := by
  refine ⟨fun _ => s.aligned _,?_⟩
  intro i
  obtain ⟨j,l⟩ : ∃j,r (i+1)=r i+1+j :=
    ⟨r (i+1)-(r i+1),Nat.add_sub_of_le (e i).2.2.1 |>.symm⟩
  rw [l]
  clear l
  induction j with
  | zero => exact s.later _
  | succ j ih => exact Nat.lt_trans ih (s.later _)

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def station (x : Row) := adjust (output x (pulses Script.P (Script.word q s)))

theorem supplied : Meter.Schedule (pulses Script.P (Script.word q s)) :=
  subset (D:=TrackOrigin.delivered q s) (r:=listen (literal Script.P (Script.word q s)))
    (TrackOrigin.supply q s) (reading (Script.correct q s)).1

theorem truth (y : Meter.Ready x (Meter.slot 0)) :
    station q s x=digit (dates Script.P (Script.word q s) false
      (listen (literal Script.P (Script.word q s)))) :=
  follows tuned (Script.correct q s) (lead _ _ _) (supplied q s) y

theorem result (y : Meter.Ready x (Meter.slot 0)) (k : Nat) :
    (∃i,k≤i ∧ pattern (station q s x) i) ↔ Halts (Two.step q) (Two.stopped q) s := by
  rw [truth q s y]
  exact detection tuned (Script.correct q s) (reading (Script.correct q s)).1 false k

theorem repeating (y : Meter.Ready x (Meter.slot 0)) :
    (∃i,∀k,pattern (station q s x) (i+k) ↔ k%4=0) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  rw [truth q s y]
  exact cadence tuned (Script.correct q s) (reading (Script.correct q s)).1 false

theorem receiver :
    ∃a : Encoding,∀{m : Nat} (p : Fin m → Two.Instr (Fin m)) (u : Two.Config (Fin m)) (k : Nat),
      (∃i,k≤i ∧ pattern (station p u (a.row [])) i) ↔ Halts (Two.step p) (Two.stopped p) u := by
  obtain ⟨a,y⟩ := Meter.stationary
  exact ⟨a,fun p u k => result p u y k⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
