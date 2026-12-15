import Rule30.CompassQueueMaskSource

/-!
Uniformity in the tape. The compiler uses the input length, the
chosen generation and the minimum delay. All data-dependent Queue
cells come from the unchanged words and the fixed zero blocks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask
open Pulse (Word)
open CTS (initial next halted)
open Degree (grow)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.Report)

theorem Trial.correct {c : Trial} {w : Word} {r wait : Nat}
    (a : c.valid w.length r wait) :
    Degree.picked r (c.date w.length r wait) (tape w c.mask)=true ↔ true∉w := by
  have e : c.date w.length r wait+launch 0 (tape w c.mask)=
      c.atZero w.length r wait+(2*weight 8 w)*c.step w.length := by
    rw [clocks,Trial.date,Trial.atZero,Trial.width,Trial.step]
    omega
  rw [Degree.value,e,size]
  constructor
  · intro b v
    have u := (positive (Q:=8) (by decide) w).mpr v
    have d := a.2.2 _ (included w) (by omega)
    exact Bool.false_ne_true (d.symm.trans b)
  intro v
  have u : weight 8 w=0 := by
    have h := (positive (Q:=8) (by decide) w).mp
    by_cases e : 0<weight 8 w
    · exact False.elim (v (h e))
    omega
  rw [u,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  exact a.2.1

def choice (m r wait : Nat) := plan (max 1 m) r wait (by omega)
def width (m r wait : Nat) := (choice m r wait).width (max 1 m)
def capture (m r wait : Nat) := (choice m r wait).date (max 1 m) r wait
def payload (r wait : Nat) (w : Word) := tape (literal w) (choice w.length r wait).mask
def board (r wait : Nat) (w : Word) :=
  Degree.board r (capture w.length r wait) (payload r wait w)
def sensor (r wait : Nat) (w : Word) :=
  Degree.picked r (capture w.length r wait) (payload r wait w)

theorem extent (r wait : Nat) (w : Word) : (payload r wait w).length=width w.length r wait := by
  rw [payload,size,count]
  rfl

theorem delayed (m r wait : Nat) :
    Degree.beginAt (width m r wait) r wait≤capture m r wait := Nat.le_add_right ..

theorem successful (m r wait : Nat) : (choice m r wait).valid (max 1 m) r wait :=
  works _ _ _ _

theorem preserves (r wait : Nat) (w : Word) :
    true∈payload r wait w ↔ true∈w := by
  have e : 0<weight (8^(literal w).length) (choice w.length r wait).mask := by
    rw [count]
    exact (successful w.length r wait).1
  rw [payload,present e,unchanged]

theorem equivalent (r wait : Nat) (w : Word) :
    Halts next halted (initial grow (payload r wait w)) ↔ Halts next halted (initial grow w) := by
  rw [source,source,preserves]

theorem captured (r wait : Nat) (w : Word) : sensor r wait w=true ↔ true∉w := by
  have e : (choice w.length r wait).valid (literal w).length r wait := by
    rw [count];exact successful ..
  have z := Trial.correct (w:=literal w) e
  rw [count,unchanged] at z
  exact z

theorem reports (r wait : Nat) (w : Word) :
    Ray.Report (board r wait w)
      (Station.due (Degree.tick (capture w.length r wait))) (decide (true∉w)) := by
  have h : sensor r wait w=decide (true∉w) := by
    rw [Bool.eq_iff_iff,captured,decide_eq_true_eq]
  rw [←h]
  exact Degree.sensor ..

theorem detects (r wait : Nat) (w : Word) :
    alarm.eventually (board r wait w) ↔ Halts next halted (initial grow w) := by
  rw [board,Degree.observed,source]
  exact captured ..

theorem carried (r wait : Nat) {w : Word} (a : true∈w) :
    let v := payload r wait w
    Degree.generated (Degree.localBoard r (capture w.length r wait) v)
      r (launch 0 v) (Degree.slot v.length r) (v.count true) :=
  Degree.repeated _ _ ((preserves _ _ _).mpr a)

theorem emptied (r wait : Nat) {w : Word} (a : true∉w) :
    let v := payload r wait w
    terminal (Degree.localBoard r (capture w.length r wait) v) v :=
  ends _ _ (by rw [preserves];exact a)

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
