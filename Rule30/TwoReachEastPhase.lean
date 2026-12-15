import Rule30.TwoReachEastClock

/-!
A 537-cell eastern prefix cycles through four words every 195 ticks.
Both low bits of the resulting unbounded phase count, and every
Boolean function of the two bits, occur as individual physical sites.
The right exterior beyond this prefix is arbitrary at each start.
-/
namespace Rule30.Two.Reach.East.Dial
open Recurrent Packet Plan.Packed Stride
open Routing.Op (LeftEq)
open Feedback.Five (packet)

abbrev Phase := Fin 4

def word (q : Phase) := [
  0xaccbf1da2686c9baa3c8ffda92479ea5a3b4b67dd3a02acb774e3914076717a40b86b8cdf5b1ac1287249cfcb24f5e5f631c2171206530390473fed6c8a33cbde8c44e,
  0xd17170b87c882e9a5b84dce41a4d87718da509a26256d2aa39b742c2af38eadc2b04f3b86efe5ccc57249cfcb24f5e5f631c2171206530390473fed6c8a33cbde8c44e,
  0x624314b82686c9baa3c8ffda92479ea5a3b4b67dd3a02acb774e3914076717a40b86b8cdf5b1ac1287249cfcb24f5e5f631c2171206530390473fed6c8a33cbde8c44e,
  0x15693e1027c882e9a5b84dce41a4d87718da509a26256d2aa39b742c2af38eadc2b04f3b86efe5ccc57249cfcb24f5e5f631c2171206530390473fed6c8a33cbde8c44e][q.val]!

private def stock := 0x892959c838e10ef7c7f5aa3dad7a3905d83c956a456f57e92e513afb30ef56f52669eea

def premise (q : Phase) := join 1 285 stock (word q)

private def plan (q : Phase) := Stride.parse ([
  "133333333333333333333133333333333333333313333333333313333133133333333",
  "33333333333333333333333333333333333333333333333333333333333333333",
  "1313333133333333313333333133333133133333333333333133113333133333333313333",
  "33331133333133333333333333133333333333333311333313333313313333333333333"][q.val]!)

/-- Least site encoding each of the 16 four-entry truth tables. -/
def tap (table : Fin 16) : Nat :=
  [0,510,525,535,514,215,509,507,536,505,212,517,529,521,534,1][table.val]!

private theorem left_word : Has rotations.tape (-285) 285 stock := by
  have v : ∀ i : Fin 285, stock.testBit i.val=
      Feedback.Five.Dwell.profile (-285+i.val) := by decide +kernel
  exact fun i l => v ⟨i,l⟩

set_option maxHeartbeats 3000000 in
private theorem valid (q : Phase) :
    elapsed (plan q)=195 ∧
      checkSteps (word (q+1)) 537 822 (premise q) (plan q)=true := by
  decide +revert +kernel

theorem lookup (q : Phase) (table : Fin 16) :
    tap table<537 ∧ (word q).testBit (tap table)=table.val.testBit q.val := by
  decide +revert +kernel

theorem guard (q : Phase) : agree 11 (word q) (Monitor.Wide.word false 0)=true ∧
    agree 8 (word q) (packet 0)=true := by decide +revert +kernel

structure Ready (x : Row) (q : Phase) : Prop where
  west : LeftEq x rotations.tape
  east : Has x 0 537 (word q)

variable {x : Row} {q : Phase}

theorem Ready.input (h : Ready x q) : Has x (-285) 822 (premise q) := by
  have w : Has x (-285) 285 stock := fun i e =>
    (left_word i e).trans (h.west _ (by omega)).symm
  exact w.append h.east

theorem Ready.next (h : Ready x q) : Ready (frame x 15) (q+1) := by
  have g := Stride.sound h.input (valid q).2
  rw [(valid q).1] at g
  refine ⟨Stock.invariant h.west _,?_⟩
  intro i hi
  rw [g i hi,frame]
  congr 1
  omega

def phase (n : Nat) : Phase := ⟨n%4,by omega⟩

theorem phase_step (n : Nat) : phase (n+1)=phase n+1 := by
  apply Fin.ext
  change (n+1)%4=(n%4+1)%4
  omega

private theorem associate (u v : Phase) : u+(v+1)=u+v+1 := by decide +revert +kernel

theorem Ready.advance (h : Ready x q) (n : Nat) :
    Ready (frame x (15*n)) (q+phase n) := by
  induction n with
  | zero => rw [Nat.mul_zero,frame_zero,show phase 0=0 by rfl,Fin.add_zero];exact h
  | succ n ih =>
    rw [Nat.mul_succ,frame_add,phase_step,associate]
    exact ih.next

theorem Ready.flag (h : Ready x q) (table : Fin 16) :
    x (tap table)=table.val.testBit q.val :=
  by simpa only [Int.zero_add] using (h.east (tap table) (lookup q table).1).symm.trans (lookup q table).2

end Rule30.Two.Reach.East.Dial
