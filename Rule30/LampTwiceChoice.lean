import Rule30.LampFifthResult

/-!
An earlier write at site five can control whether a later write
to that very site is read. The later test now has one fixed date,
eight ticks before the low alarm. The first comparison must keep
the gate high even if site five is changed again on the later row.
-/
namespace Rule30.Quick.LampTwice

open LampFifth (before after valid reset)
open LampLag (Board Fits moves inputs inv change lanes)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def logic (a b c : Bool) := a && !(b && c)

def armed (u : Row) := logic (u 3) (u 4) (u 6)
def wordArm (w : Nat) := logic (w.testBit 2) (w.testBit 3) (w.testBit 5)

def pick (a b c d e f : Bool) : Nat :=
  if b then
    if d then (if c then (if f then 7 else 5) else 4)
    else if a then 5 else if c then 4 else if e then 7 else 3
  else if c then (if d then 4 else 3) else 7

def time (x : Nat) :=
  let y := sweep x 2
  pick (y.testBit 1) (y.testBit 2) (y.testBit 4) (y.testBit 5) (y.testBit 7) (y.testBit 9)

def schedule (x : Nat) := if enable x then time x else reset x

/-- A stronger success condition. Both choices of the later input
must give a high answer once the earlier change has been undone. -/
def clear (x t : Nat) :=
  valid x t && !wordArm (sweep (after x 4 t) 7)

namespace Batch

open LampFifth.Batch (select select_bit final hit hit_bit disabled fit ok ok_bit)

def checked (X : Board) (t : Nat) :=
  let v := moves (change (moves X t) 4) (7-t)
  let w := moves (LampLag.tick false v) 7
  ok X t &&& inv (w 2 &&& inv (w 3 &&& w 5))

def on (X : Board) :=
  let y := moves X 2
  select (y 2)
    (select (y 5)
      (select (y 4) (select (y 9) (checked X 7) (checked X 5)) (checked X 4))
      (select (y 1) (checked X 5) (select (y 4) (checked X 4)
        (select (y 7) (checked X 7) (checked X 3)))))
    (select (y 4) (select (y 5) (checked X 4) (checked X 3)) (checked X 7))

def off (X : Board) :=
  select (X 3) (select (X 4) (checked X 1) (checked X 4))
    (select (X 7 &&& inv (X 5)) (checked X 3) (checked X 7))

theorem enabled : hit inputs &&& inv (on inputs)=0 := by decide +kernel
theorem recovered : hit disabled &&& inv (off disabled)=0 := by decide +kernel

variable {X : Board} {x j : Nat}

theorem checked_bit (p : Fits X x j 21) (h : j<lanes) (t : Nat) (l : t≤7) :
    (checked X t).testBit j=clear x t := by
  have r : Fits (moves X t) (sweep x t) j (14+(7-t)) :=
    Fits.moves (by rw [show 14+(7-t)+t=21 by omega];exact p) h
  have v : Fits (moves (change (moves X t) 4) (7-t)) (before x 4 t) j 14 :=
    (r.change h 4).moves h
  have y := final v
  have w := Fits.moves (k:=6) (t:=7) y h
  simp only [checked,clear,wordArm,logic,Nat.testBit_and,LampLag.invert h,ok_bit p h t l,
    w 2 (by decide),w 3 (by decide),w 5 (by decide)]
  rfl

theorem on_bit (p : Fits X x j 21) (h : j<lanes) :
    (on X).testBit j=clear x (time x) := by
  have q : Fits (moves X 2) (sweep x 2) j 19 := p.moves h
  simp only [on,select_bit h,q 1 (by decide),q 2 (by decide),q 4 (by decide),
    q 5 (by decide),q 7 (by decide),q 9 (by decide),checked_bit p h 3 (by decide),
    checked_bit p h 4 (by decide),checked_bit p h 5 (by decide),checked_bit p h 7 (by decide),
    time,pick]
  repeat' first | split | rfl

theorem off_bit (p : Fits X x j 21) (h : j<lanes) :
    (off X).testBit j=clear x (reset x) := by
  simp only [off,select_bit h,Nat.testBit_and,LampLag.invert h,p 3 (by decide),
    p 4 (by decide),p 5 (by decide),p 7 (by decide),checked_bit p h 1 (by decide),
    checked_bit p h 3 (by decide),checked_bit p h 4 (by decide),checked_bit p h 7 (by decide),
    reset,LampFifth.recovery]
  repeat' first | split | rfl

end Batch

theorem every {x : Nat} (h : Ready x) (p : mark (Quick.next (Quick.next x))=true) :
    clear x (schedule x)=true := by
  have l := Nat.mod_lt (x/2^2) (show 0<lanes by decide)
  cases b : enable x with
  | true =>
    have q := LampLag.fit (x:=x) ⟨h,b⟩
    have e := congrArg (fun n : Nat => n.testBit (x/2^2%lanes)) Batch.enabled
    dsimp only at e
    rw [Nat.testBit_and,LampFifth.Batch.hit_bit q l,p,Bool.true_and,LampLag.invert l,
      Batch.on_bit q l,Nat.zero_testBit,Bool.not_eq_false'] at e
    rw [schedule,b];exact e
  | false =>
    have q := LampFifth.Batch.fit h b
    have e := congrArg (fun n : Nat => n.testBit (x/2^2%lanes)) Batch.recovered
    dsimp only at e
    rw [Nat.testBit_and,LampFifth.Batch.hit_bit q l,p,Bool.true_and,LampLag.invert l,
      Batch.off_bit q l,Nat.zero_testBit,Bool.not_eq_false'] at e
    rw [schedule,b];exact e

end Rule30.Quick.LampTwice
