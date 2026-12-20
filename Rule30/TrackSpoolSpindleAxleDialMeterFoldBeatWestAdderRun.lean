import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdder

/-! Arbitrary little-endian addition with the full outgoing carry. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

abbrev Word := List Digit
def compile (w : Word) := w.flatMap pulses
def number (f : Digit → Bool) : Word → Nat
  | [] => 0
  | p::w => (f p).toNat+2*number f w
def first := number Prod.fst
def second := number Prod.snd
def final (c : Bool) : Word → Bool
  | [] => c
  | p::w => final (carry p c) w
def result (x : Row) (t : Nat) := ray x t 4

/-- Successive raw sum cells followed by the final raw carry. -/
def read (x : Row) (t : Nat) : Nat → Nat
  | 0 => (result x t).toNat
  | n+1 => (result x (t+4)).toNat+2*read x (t+6) n

def Machine (x : Row) (t : Nat) (c : Bool) (w : Word) :=
  Ready (ray x t) (compile w) (acc c)

theorem size (w : Word) : (compile w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [show compile (p::w)=pulses p++compile w by simp [compile],
      List.length_append,ih,show (pulses p).length=6 by rfl,List.length_cons]
    omega

variable {x : Row} {t : Nat} {p : Digit} {c : Bool} {w : Word}

theorem Machine.here (h : Machine x t c w) : result x t=c := h.result

theorem Machine.front (h : Machine x t c (p::w)) :
    Ready (ray x t) (head p++(tail++compile w)) (acc c) := by
  simpa only [Machine,compile,List.flatMap_cons,pulses,List.append_assoc] using h

theorem Machine.inputs (h : Machine x t c (p::w)) :
    ray x t 0=(!p.1) ∧ ray x (t+2) 0=(!p.2) := by
  have z := h.front
  have r := z.next.next.pair
  rw [←Carrier.add,←Carrier.add,show t+1+1=t+2 by omega] at r
  exact ⟨congrArg Prod.snd z.pair,congrArg Prod.snd r⟩

theorem Machine.midpoint (h : Machine x t c (p::w)) :
    Ready (ray x (t+4)) (tail++compile w) (mid p c) := by
  rw [Carrier.add]
  exact h.front.run

theorem Machine.sum (h : Machine x t c (p::w)) :
    result x (t+4)=plus p c := h.midpoint.result.trans (table p c).1

theorem Machine.next (h : Machine x t c (p::w)) :
    Machine x (t+6) (carry p c) w := by
  have f := h.midpoint.run
  rw [show tail.length=2 by rfl,←Carrier.add,show t+4+2=t+6 by omega,(table p c).2.1] at f
  exact f

theorem Machine.add (h : Machine x t c w) :
    read x t w.length=first w+second w+c.toNat := by
  induction w generalizing t c with
  | nil => rw [List.length_nil,read,h.here];simp [first,second,number]
  | cons p w ih =>
    rw [List.length_cons,read,h.sum,ih h.next]
    have a := (table p c).2.2.2
    simp only [first,second,number] at *
    omega

theorem Machine.after (v : Word) (h : Machine x t c (w++v)) :
    Machine x (t+6*w.length) (final c w) v := by
  induction w generalizing t c with
  | nil => simpa using h
  | cons p w ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,final,show t+6*(w.length+1)=t+6+6*w.length by omega]
    exact ih h.next

theorem Machine.out (h : Machine x t c w) :
    result x (t+6*w.length)=final c w :=
  (Machine.after (w:=w) [] (by simpa using h : Machine x t c (w++[]))).here

theorem bound (f : Digit → Bool) (w : Word) : number f w<2^w.length := by
  induction w with
  | nil => simp [number]
  | cons p w ih =>
    rw [List.length_cons,Nat.pow_succ,number]
    have h : (f p).toNat≤1 := by cases f p <;> decide
    omega

theorem arithmetic (w : Word) (c : Bool) :
    final c w=true ↔ 2^w.length≤first w+second w+c.toNat := by
  induction w generalizing c with
  | nil => cases c <;> decide
  | cons p w ih =>
    rw [final,ih,List.length_cons,Nat.pow_succ]
    have d := (table p c).2.2.2
    have a : (plus p c).toNat≤1 := by cases plus p c <;> decide
    simp only [first,second,number] at *
    omega

theorem Machine.overflow (h : Machine x t c w) :
    result x (t+6*w.length)=true ↔ 2^w.length≤first w+second w+c.toNat := by
  rw [h.out,arithmetic]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
