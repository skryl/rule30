import Rule30.RecurrentRangeSwitch

/-!
The physical register occupies two cells 6,331 positions apart.
At a visit the mode holds and the second cell undergoes a NAND,
with one input supplied in complemented form by the mode.
-/
namespace Rule30.Recurrent.Range
open Packet Plan.Packed Routing.Op

def Ready (x : Row) (a b : Bool) := (code a b).Board x
def read (x : Row) := (x mode, x latch)
def event (x : Row) (t : Nat) := read (frame x (16*t))
def invert (x : Row) (i : Nat) : Row := fun j => x j ^^ decide (j=↑i)

variable {x : Row} {a b : Bool}

theorem Ready.shows (h : Ready x a b) : read x=(a,a || b) := by
  have v := h.2
  have p : (pattern a b).testBit mode=x (mode:Int) := by
    rw [←Int.zero_add (mode:Int)]
    exact v _ (by change mode<size; decide)
  have q : (pattern a b).testBit latch=x (latch:Int) := by
    rw [←Int.zero_add (latch:Int)]
    exact v _ (by change latch<size; decide)
  exact Prod.ext (p.symm.trans (layout a b).1) (q.symm.trans (layout a b).2.1)

theorem Ready.links (h : Ready x a b) : Far.Running x 0 := by
  exact ⟨h.1,h.2.replace (by change 699≤size; decide) (layout a b).2.2⟩

theorem Ready.next (h : Ready x a b) : Ready (frame x 16) a (!b) :=
  (h.travelled 16).trim (turns a b)

theorem Ready.forever (h : Ready x a b) (n : Nat) :
    Ready (frame x (16*n)) a (b ^^ decide (n%2=1)) := by
  induction n with
  | zero => simpa [frame_zero]
  | succ n ih =>
    have e : (b ^^ decide ((n+1)%2=1))=(!(b ^^ decide (n%2=1))) := by
      by_cases p : n%2=1
      · simp [p,show (n+1)%2≠1 by omega]
      · simp [p,show (n+1)%2=1 by omega]
    rw [Nat.mul_succ,frame_add,e]
    exact ih.next

theorem Ready.reuse (h : Ready x a b) (n : Nat) :
    event x (n+1)=(a, a || !(event x n).2) := by
  rw [event,Nat.mul_succ,frame_add,(h.forever n).next.shows,event,(h.forever n).shows]
  cases a <;> simp

theorem Ready.edit (h : Ready x a b) (i : Nat) :
    (toggled a b i).Board (invert x i) := by
  constructor
  · intro j hj
    rw [invert,decide_eq_false (show j≠↑i by omega),Bool.xor_false]
    exact h.1 j hj
  intro k hk
  have u : (pattern a b).testBit k=x (0+k) := h.2 k hk
  simp only [toggled,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,u,invert,
    Int.zero_add, Int.ofNat_inj]
  simp [eq_comm]

theorem Ready.write (h : Ready x a b) :
    Ready (frame (invert x latch) 32) a (!b) :=
  ((h.edit latch).travelled 32).trim (writes a b)

theorem Ready.change (h : Ready x a b) :
    Ready (frame (invert x mode) 2336) (!a) true :=
  ((h.edit mode).travelled 2336).trim (changeMode a b)

end Rule30.Recurrent.Range
