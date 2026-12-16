import Rule30.QueueVetoCarryFind

/-! Build a clock directly from the alarm-equipped board.
At retained ranks the search recovers the same taps and their
whole histories. It continues to arbitrary depth past the cut. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (rank)
open Rekey (row offset back dueAt)

variable (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat)
variable (h : 2∣q.P)

def delay := dueAt p q k r+1034844
include h

theorem changes :
    Cycle.Active (run (row p q w s k r) (1+delay p q k r)) 1048576 := by
  have g := Chorus.covered (Rekey.linked p q w s k r h).input.toReadyAt
  rw [delay,Nat.add_left_comm,←Nat.add_assoc]
  exact stored g

theorem through (j u : Nat) (v : j≤rank k) (i : Int) (l : q.tap j≤i) :
    q.after (back p q w s k r) u i=q.stream (s+u) i := by
  rw [←q.clock]
  apply Rekey.observed p q w s k r h
  rcases Nat.eq_or_lt_of_le v with rfl|b
  · exact l
  exact Int.le_trans (Int.le_of_lt (q.decreasing b)) l

theorem headReturn :
    ∀i≥q.tap 0+1,frame (back p q w s k r) q.P i=back p q w s k r i := by
  intro i l
  have a := through p q w s k r h 0 1 (by omega) i (by omega)
  have b := through p q w s k r h 0 0 (by omega) i (by omega)
  rw [Panel.after,Nat.mul_one] at a
  rw [q.origin,Nat.add_zero] at b
  have e := q.periodic s 0 1 i (by omega)
  rw [Nat.pow_zero,Nat.one_mul] at e
  exact a.trans (e.trans b.symm)

def device := build (row p q w s k r) (offset p q w s k r) (q.tap 0+1)
  (delay p q k r) q.P 1048576 (changes p q w s k r h) (q.e.positive _) (headReturn p q w s k r h)

local notation "C" => device p q w s k r h

theorem plate (j : Nat) (v : j≤rank k) :
    Rightmost ((C).row (2^j)) (C).x (q.tap j) := by
  constructor
  · have a := through p q w s k r h j (2^j) v (q.tap j) (Int.le_refl _)
    have b := through p q w s k r h j 0 v (q.tap j) (Int.le_refl _)
    have e := q.stride s j 1
    rw [Nat.mul_one,decide_eq_true (by decide : 1%2=1),Bool.xor_true] at e
    rw [q.origin,Nat.add_zero] at b
    rw [e,←b] at a
    change q.after (back p q w s k r) (2^j) _ ≠ back p q w s k r _
    rw [a]
    simp
  intro i l
  have a := through p q w s k r h j (2^j) v i (by omega)
  have b := through p q w s k r h j 0 v i (by omega)
  have e := q.periodic s j 1 i l
  rw [Nat.mul_one] at e
  rw [q.origin,Nat.add_zero] at b
  exact a.trans (e.trans b.symm)

theorem kept (j : Nat) (v : j≤rank k) : (C).tap j=q.tap j :=
  ((C).change j).unique (plate p q w s k r h j v)

theorem unchanged (j u : Nat) (v : j≤rank k) :
    (C).row u ((C).tap j)=q.stream (s+u) (q.tap j) := by
  rw [kept p q w s k r h j v]
  exact through p q w s k r h j u v _ (Int.le_refl _)

theorem far (j : Nat) :
    cut (offset p q w s k r) (delay p q k r) (q.P*2^j) 1048576≤(C).tap j :=
  bounds (changes p q w s k r h) (q.e.positive _) (headReturn p q w s k r h) j

theorem raw (j u : Nat) :
    (C).row u ((C).tap j)=run (row p q w s k r) (1+q.P*u)
      ((C).tap j+offset p q w s k r+↑(1+q.P*u:Nat)) :=
  translated ..

end Rule30.QueueVeto.Carry
