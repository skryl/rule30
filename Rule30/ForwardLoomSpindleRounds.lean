import Rule30.ForwardLoomSpindleFIFO

/-! Each of the first two data cells has a separate generated
descendant after one sweep. The third can be a spare or a third
independent payload. After two sweeps all data are back. -/
namespace Rule30.ForwardLoom.Spindle
open Bobbin (source stride)
open HiddenTile.Ivy.Fifo (line)
open HiddenTile.Holly.Home.Nine (detector found)

def turns (d : Nat) (r : Nat) := (d+1)*r
def moment (d r : Nat) := stride*turns d r
def records (three : Bool) : Nat := if three then 3 else 2
def reverse (three : Bool) (s : Slots) : Slots := ⟨!s.a,!s.b,if three then !s.c else s.c⟩

def rotate (three : Bool) (s : Slots) : Nat → Slots
  | 0 => s
  | k+1 => next three (rotate three s k)

theorem base (d r : Nat) (three : Bool) : pace d three (turns d r)=shift three := by
  rw [pace,turns,Nat.mul_mod_right,if_pos rfl]

theorem wait (d r j : Nat) (l : j≤d) (three : Bool) (s : Slots) :
    eval (pace d three) s (turns d r+(j+1))=
      next three (eval (pace d three) s (turns d r)) := by
  induction j with
  | zero => rw [eval,base];rfl
  | succ j ih =>
    rw [←Nat.add_assoc,eval,ih (by omega)]
    have e : pace d three (turns d r+(j+1))=.keep := by
      rw [pace,turns,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega),if_neg (by omega)]
    rw [e];rfl

theorem lap (d r : Nat) (three : Bool) (s : Slots) :
    eval (pace d three) s (turns d r)=rotate three s r := by
  induction r with
  | zero => rw [turns,Nat.mul_zero];rfl
  | succ r ih =>
    rw [show turns d (r+1)=turns d r+(d+1) by unfold turns;rw [Nat.mul_succ],
        wait d r d (Nat.le_refl _),ih,rotate]

theorem sweep (three : Bool) (s : Slots) (r : Nat) :
    rotate three s (r+records three)=reverse three (rotate three s r) := by
  cases three <;> rfl

theorem cycle (three : Bool) (s : Slots) (r : Nat) :
    rotate three s (r+records three+records three)=rotate three s r := by
  rw [sweep,sweep]
  cases three <;> simp [reverse]

variable {x : Row} {d : Nat} {three : Bool} {s : Slots}

theorem At.tape (g : At x (pace d three) 0 s) (k : Nat) :
    line source (queue d three 0 s) (5*k)=
      queue d three (k%(d+1)) (Spindle.read (run x (stride*k))) := by
  rw [(g.after k).read,exact]

theorem At.cells (g : At x (pace d three) 0 s) (r : Nat) :
    Spindle.read (run x (moment d r))=rotate three s r := by
  rw [moment,(g.after _).read,lap]

theorem At.held (g : At x (pace d three) 0 s) (r j : Nat) (l : j≤d) :
    Spindle.read (run x (stride*(turns d r+(j+1))))=next three (rotate three s r) := by
  rw [(g.after _).read,wait d r j l,lap]

theorem At.tail (g : At x (pace d three) 0 s) (r j : Nat) (l : j≤d) :
    run x (stride*(turns d r+(j+1))) (if three then 7 else 6)=
      !(run x (moment d r) 4) := by
  have u (y : Row) : y (if three then 7 else 6)=last three (Spindle.read y) := by
    cases three <;> rfl
  have v (y : Row) : y 4=(Spindle.read y).a := rfl
  rw [u (run x (stride*(turns d r+(j+1)))),v (run x (moment d r)),g.held _ _ l,g.cells]
  cases three <;> rfl

theorem At.onePass (g : At x (pace d three) 0 s) (r : Nat) :
    Spindle.read (run x (moment d (r+records three)))=
      reverse three (Spindle.read (run x (moment d r))) := by rw [g.cells,g.cells,sweep]

theorem At.twoPasses (g : At x (pace d three) 0 s) (r : Nat) :
    Spindle.read (run x (moment d (r+records three+records three)))=
      Spindle.read (run x (moment d r)) := by rw [g.cells,g.cells,cycle]

theorem At.silent (g : At x (pace d three) 0 s) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  apply g.quiet
  intro k
  unfold pace
  split
  · cases three <;> decide
  decide

end Rule30.ForwardLoom.Spindle
