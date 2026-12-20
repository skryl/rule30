import Rule30.LampStopShuttle
import Rule30.LampStopLoomEdit

/-!
One common trit receiver for every input of equal length. The group
of each ticket toggles the phase iff the ticket is high. A last swap
makes phase zero the positive alarm. No part of the encoder counts
the number of high tickets.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def instruction (b : Bool) := Loom.group true (!b)
def script (w : Word) := w.flatMap instruction
def commands (bs : Word) := script (stream bs) ++ [0]
def loader : Loader := fun bs => (stateBit true,commands bs)
def code := encoding loader
def width (l : Nat) := 16*l+17
def time (l : Nat) := 216*width l
def date (l : Nat) := time l+21
def parity (bs : Word) := decide (bs.count false%2=0)
def change (p b : Bool) := if b then !p else p

theorem size (b : Bool) : (instruction b).length=8 := Loom.size _ _

theorem extent (w : Word) : (script w).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [script,List.flatMap_cons,List.length_append,size,←script,ih,List.length_cons]
    omega

theorem full (bs : Word) : (commands bs).length=width bs.length := by
  rw [commands,List.length_append,extent,length,show ([0]:Commands).length=1 from rfl]
  unfold width
  omega

theorem advance (p b : Bool) :
    trit.execute (stateBit p) (instruction b)=stateBit (change p b) := by
  cases p <;> cases b <;> decide +kernel

theorem scan (p : Bool) (w : Word) :
    trit.execute (stateBit p) (script w)=stateBit (p ^^ decide (w.count true%2=1)) := by
  induction w generalizing p with
  | nil => simp [script,Machine.execute]
  | cons b w ih =>
    rw [script,List.flatMap_cons,Machine.execute_append,advance,←script,ih]
    cases b
    · simp [change]
    rw [List.count_cons_self]
    have e : decide ((w.count true+1)%2=1)=(!decide (w.count true%2=1)) := by
      by_cases h : w.count true%2=1
      · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
      rw [decide_eq_false h,decide_eq_true (by omega)];rfl
    rw [e]
    cases p <;> cases decide (w.count true%2=1) <;> rfl

theorem cursor (bs : Word) :
    trit.execute (stateBit true) (script (stream bs))=stateBit (parity bs) := by
  rw [scan,count,parity]
  have e := total bs
  by_cases h : bs.count false%2=0
  · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [decide_eq_false h,decide_eq_true (by omega)];rfl

theorem terminal (bs : Word) :
    trit.execute (stateBit true) (commands bs)=stateBit (!parity bs) := by
  rw [commands,Machine.execute_append,cursor]
  cases parity bs <;> rfl

theorem loaded (bs : Word) :
    Loom.Trail (code.row bs) (width bs.length) 0 (stateBit true) (commands bs) := by
  rw [←full]
  exact Loom.preparedTrace loader bs

theorem register (bs : Word) :
    Loom.sample (code.row bs) (width bs.length) (width bs.length-1)=parity bs := by
  have a := (loaded bs).split.1.endState
  rw [cursor,extent,length,Nat.zero_add,
      show 8*(2*(bs.length+1))=width bs.length-1 by unfold width;omega] at a
  exact a.phaseBit

theorem common (bs cs : Word) (h : bs.length=cs.length) (i : Int) (l : i≤ -↑(time bs.length)) :
    code.row bs i=code.row cs i := by
  apply independent
  · simp only [loader,full,h]
  · simp only [loader,full]
    unfold time at l;omega

theorem train (bs : Word) (t : Nat) :
    pulse.fires (run (code.row bs) t) ↔
      date bs.length≤t ∧ (t-date bs.length)%17=0 ∧ Halts CTS.next CTS.halted (source bs) := by
  have u := activated loader bs _ (terminal bs) t
  rw [halts]
  simp only [loader,full,parity,Bool.not_eq_true',decide_eq_false_iff_not] at u
  rw [show bs.count false%2=1 ↔ ¬bs.count false%2=0 by omega]
  exact u

theorem detects (bs : Word) :
    pulse.eventually (code.row bs) ↔ Halts CTS.next CTS.halted (source bs) := by
  constructor
  · rintro ⟨t,h⟩
    exact ((train _ _).mp h).2.2
  exact fun h => ⟨date bs.length,(train _ _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

end Rule30.LampStop.Shuttle
