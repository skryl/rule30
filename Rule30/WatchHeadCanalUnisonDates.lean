import Rule30.WatchHeadCanalUnisonCode

import Rule30.HiddenTileIvyTape

/-! Post-exhaustion empty launch dates continue to increase.
These are virtual inspections after the last command. The orbit
never stops or resets. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
abbrev tapeAt := HiddenTile.Ivy.Fifo.line
open Fast (Clock)
variable (p : CTS.Program) (w : Word)

def date (k : Nat) := Queue.launch (3*k) (tapeAt p w k)
def elapsed (k : Nat) := date p w k-Queue.launch 0 w

theorem later (k : Nat) : date p w k<date p w (k+1) := by
  have h : Queue.phase p (3*k)=HiddenTile.Ivy.Fifo.cursor p k := by
    apply Fin.ext
    change 3*k/3%p.size=k%p.size
    rw [show 3*k/3=k by omega]
  rw [date,date,tapeAt,HiddenTile.Ivy.Fifo.tick,Nat.mul_succ]
  cases HiddenTile.Ivy.Fifo.line p w k with
  | nil =>
    rw [HiddenTile.Ivy.Fifo.takeOne,Queue.vacant,Queue.vacant,Nat.pow_add]
    have z := Nat.two_pow_pos (3*k)
    omega
  | cons b v =>
    have e : HiddenTile.Ivy.Fifo.takeOne (HiddenTile.Ivy.Fifo.table p k) (b::v)=
        v++Queue.production p (3*k) b := by
      cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne,HiddenTile.Ivy.Fifo.table,Queue.production,h]
    rw [e,←(Queue.crossed ..).2]
    have z := (Queue.crossed p (3*k) b v).1
    omega

theorem startAge (k : Nat) : Queue.launch 0 w+k≤date p w k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h := later p w k
    omega

theorem absolute (k : Nat) : Queue.launch 0 w+elapsed p w k=date p w k :=
  Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right ..) (startAge p w k))

theorem recurrent {k : Nat} (e : tapeAt p w k=[]) (n : Nat) :
    tapeAt p w (k+n)=[] ∧ date p w (k+n)=2^(3*(k+n)) := by
  have h : tapeAt p w (k+n)=[] := by
    induction n with
    | zero => exact e
    | succ n ih =>
      rw [←Nat.add_assoc,tapeAt,HiddenTile.Ivy.Fifo.tick,←tapeAt,ih]
      rfl
  exact ⟨h,by rw [date,h,Queue.vacant]⟩

variable (q : Clock)

def start := Flare.Focus.age q (Queue.launch 0 w)
def tick (k : Nat) := q.P*elapsed p w k
def east (k : Nat) := q.tap (3*k+1)+↑(tick p w q k)
def west (k : Nat) := q.tap (3*k+2)+↑(tick p w q k)

def pair (x : Row) (k : Nat) :=
  run x (tick p w q k) (east p w q k)=false ∧
  run x (tick p w q k) (west p w q k)=false

theorem exactPair {k : Nat} (h : Ready q k) :
    pair p w q (start w q).x k ↔ tapeAt p w k=[] := by
  change ((start w q).row (elapsed p w k) (q.tap (3*k+1))=false ∧
      (start w q).row (elapsed p w k) (q.tap (3*k+2))=false) ↔ _
  rw [start,Flare.Focus.aged,absolute]
  exact Unison.exact q h _

theorem rawHead {k : Nat} (h : Ready q k) {b : Bool} {v : Word} (e : tapeAt p w k=b::v) :
    run (start w q).x (tick p w q k) (east p w q k)=b := by
  change (start w q).row (elapsed p w k) (q.tap (3*k+1))=b
  rw [start,Flare.Focus.aged,absolute,date,e,Unison.head q h]

theorem chronological (k : Nat) : tick p w q k<tick p w q (k+1) := by
  apply Nat.mul_lt_mul_of_pos_left _ q.positive
  have h := later p w k
  have a := absolute p w k
  have b := absolute p w (k+1)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
