import Rule30.LampStopShuttleBoard

/-!
Simultaneous prefix rows use only the first command packet of each
slot. The packet count includes an arbitrary continuation. The
starting register, unsupported far west and suffix need no checks.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000

def anchor (m k : Nat) := origin m-326*(8*(k:Int)+1)
def command (b : Bool) : Fin 3 := if b then 0 else 1
def Ready (x : Row) (m k : Nat) (w : Word) :=
  ∀ i b,w[i]?=some b → Has x (anchor m (k+i)) 326 (trit.command (command b))

variable {x : Row} {m k i : Nat} {w : Word} {b : Bool}

private theorem current (a : Nat → Fin 3) (h : w[i]?=some b) :
    Machine.stream (script w) a (8*i)=command b := by
  induction w generalizing i with
  | nil => simp at h
  | cons c w ih =>
    rw [script,List.flatMap_cons,←script,Machine.stream_append]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at h
      subst c
      cases b <;> rfl
    | succ i =>
      rw [Nat.mul_succ,←size c,Machine.stream_after,size]
      exact ih (by simpa using h)

theorem mounted (f : Loader) (bs : Word) (u : Commands) (h : (f bs).2=script (stream bs)++u) :
    Ready ((encoding f).row bs) (f bs).2.length 0 (stream bs) := by
  intro i b e
  have a := (prepared (f bs).1 (f bs).2).tape (8*i)
  have c : future (f bs).2 (8*i)=command b := by
    rw [future,h,Machine.stream_append]
    exact current _ e
  have v : trit.start (origin (f bs).2.length) (8*i)=anchor (f bs).2.length (0+i) := by
    rw [Machine.start,show trit.width=326 from rfl,anchor]
    omega
  rw [v,c] at a
  have w := (List.getElem?_eq_some_iff.mp e).choose
  have q : (f bs).2.length=8*(stream bs).length+u.length := by rw [h,List.length_append,extent]
  intro j l
  rw [carries f bs _ (by unfold anchor origin;omega)]
  exact a j l

theorem ready (bs : Word) : Ready (code.row bs) (width bs.length) 0 (stream bs) := by
  rw [←full]
  exact mounted loader bs [0] rfl

theorem Ready.first (h : Ready x m k (b::w)) :
    Has x (anchor m k) 326 (trit.command (command b)) := h 0 b rfl

theorem Ready.rest (h : Ready x m k (b::w)) : Ready x m (k+1) w := by
  intro i a e
  rw [show k+1+i=k+(i+1) by omega]
  exact h _ a (by simpa using e)

def age (e : Nat) := if e=0 then 0 else if e=1 then 10 else 60
def port (m k e : Nat) := anchor m k+↑(age e)
def phase (y : Row) (m e : Nat) := y (port m 0 e+186)

theorem shown (h : Has x (anchor m k) 326 (trit.command (command b))) (e : Nat) :
    Has (run x (age e)) (port m k e) 206 (evolve (trit.command (command b)) (age e)) := by
  exact h.after _ (by unfold age;split <;> (try split) <;> decide)

theorem headPhase (h : Ready x m 0 (b::w)) (e : Nat) :
    phase (run x (age e)) m e=true := by
  have u := shown h.first e 186 (by decide)
  rw [show (evolve (trit.command (command b)) (age e)).testBit 186=true by
    unfold age;split <;> (try split) <;> cases b <;> decide +kernel] at u
  exact u.symm

end Rule30.LampStop.Shuttle
