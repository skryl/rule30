import Rule30.LampFifthDate

/-!
Every low alarm has the same type of source, including one following
a recovery pass. The comparison must preserve the earlier register
value even when that value is zero. If the first round is a recovery,
the choice is made from its initial row.
-/
namespace Rule30.Quick.LampFifth

open LampLag (Board Fits lanes inputs all inv moves both low change)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def recovery (a b c d : Bool) : Nat :=
  if a then (if b then 1 else 4) else if d && !c then 3 else 7

def reset (x : Nat) : Nat :=
  recovery (x.testBit 3) (x.testBit 4) (x.testBit 5) (x.testBit 7)

def schedule (x : Nat) := if enable x then time x else reset x

/-- The comparison restores the command cell, rejoins the clock
at the first boundary with the original register value, writes
another high pair, and prevents the upcoming alarm. -/
def valid (x t : Nat) :=
  let b := enable (Quick.next x)
  let y := after x 4 t
  let z := Quick.next y
  changed x 4 t && !(before x 4 t).testBit 0 && (y.testBit 0 == b) &&
    (y.testBit 1 == b) && (b || !y.testBit 2) && LampLag.high z && !mark z

namespace Batch

def disabled : Board
| 0 | 1 | 2 => 0
| i+3 => inputs (i+3)

def same (a b : Nat) := inv (a ^^^ b)

def ok (X : Board) (t : Nat) :=
  let b := moves X 8 0
  let r := moves X t
  let v := moves (change r 4) (7-t)
  let y := LampLag.tick false v
  let z := moves y 8
  (r 4 ^^^ moves X (t-1) 4) &&& inv (v 0) &&& same (y 0) b &&&
    same (y 1) b &&& (b ||| inv (y 2)) &&& both z &&& inv (low z)

def on (X : Board) :=
  let y := moves X 2
  select (y 1) (ok X 5)
    (select (y 2) (select (y 4 ^^^ y 5) (ok X 4) (ok X 7))
      (select (y 4) (select (y 5) (ok X 4) (ok X 3)) (ok X 7)))

def off (X : Board) :=
  select (X 3) (select (X 4) (ok X 1) (ok X 4))
    (select (X 7 &&& inv (X 5)) (ok X 3) (ok X 7))

def hit (X : Board) := low (moves (moves X 8) 8)

theorem enabled : hit inputs &&& inv (on inputs)=0 := by decide +kernel
theorem recovered : hit disabled &&& inv (off disabled)=0 := by decide +kernel

variable {X : Board} {x j : Nat}

theorem fit (h : Ready x) (b : enable x=false) :
    Fits disabled x (x / 2^2 % lanes) 21 := by
  have p := Nat.mod_lt (x / 2^2) (show 0<lanes by decide)
  intro i l
  match i with
  | 0 => exact (Nat.zero_testBit _).trans b.symm
  | 1 => exact (Nat.zero_testBit _).trans (h.1.trans b).symm
  | 2 => exact (Nat.zero_testBit _).trans (h.2 b).symm
  | i+3 =>
    change (inputs ((i+1)+2)).testBit _=_
    rw [inputs,LampLag.digit,decide_eq_true p,Bool.true_and,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega),Bool.true_and,Nat.testBit_div_two_pow]

theorem same_bit (h : j<lanes) (a b : Nat) :
    (same a b).testBit j=(a.testBit j == b.testBit j) := by
  rw [same,LampLag.invert h,Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> rfl

theorem hit_bit (p : Fits X x j 21) (h : j<lanes) :
    (hit X).testBit j=mark (Quick.next (Quick.next x)) :=
  (Fits.moves (k:=5) (t:=8) (Fits.moves (k:=13) (t:=8) p h) h).low h (by decide)

theorem ok_bit (p : Fits X x j 21) (h : j<lanes) (t : Nat) (l : t≤7) :
    (ok X t).testBit j=valid x t := by
  have b : Fits (moves X 8) (Quick.next x) j 13 := p.moves h
  have r : Fits (moves X t) (sweep x t) j (14+(7-t)) :=
    Fits.moves (by rw [show 14+(7-t)+t=21 by omega];exact p) h
  have s : Fits (moves X (t-1)) (sweep x (t-1)) j (21-(t-1)) :=
    Fits.moves (by rw [show 21-(t-1)+(t-1)=21 by omega];exact p) h
  have v : Fits (moves (change (moves X t) 4) (7-t)) (before x 4 t) j 14 :=
    (r.change h 4).moves h
  have y := final v
  have z := Fits.moves (k:=5) (t:=8) y h
  simp only [ok,valid,changed,after,enable,Nat.testBit_and,Nat.testBit_or,
    LampLag.invert h,Nat.testBit_xor,same_bit h,b 0 (by decide),
    r 4 (by omega),s 4 (by omega),v 0 (by decide),y 0 (by decide),y 1 (by decide),
    y 2 (by decide),z.both (by decide),z.low h (by decide)]
  rfl

theorem on_bit (p : Fits X x j 21) (h : j<lanes) :
    (on X).testBit j=valid x (time x) := by
  have q : Fits (moves X 2) (sweep x 2) j 19 := p.moves h
  simp only [on,select_bit h,Nat.testBit_xor,q 1 (by decide),q 2 (by decide),
    q 4 (by decide),q 5 (by decide),ok_bit p h 3 (by decide),
    ok_bit p h 4 (by decide),ok_bit p h 5 (by decide),ok_bit p h 7 (by decide),time,pick]
  repeat' first | split | rfl

theorem off_bit (p : Fits X x j 21) (h : j<lanes) :
    (off X).testBit j=valid x (reset x) := by
  simp only [off,select_bit h,Nat.testBit_and,LampLag.invert h,p 3 (by decide),
    p 4 (by decide),p 5 (by decide),p 7 (by decide),ok_bit p h 1 (by decide),
    ok_bit p h 3 (by decide),ok_bit p h 4 (by decide),ok_bit p h 7 (by decide),reset,recovery]
  repeat' first | split | rfl

end Batch

theorem every {x : Nat} (h : Ready x) (p : mark (Quick.next (Quick.next x))=true) :
    valid x (schedule x)=true := by
  have l := Nat.mod_lt (x/2^2) (show 0<lanes by decide)
  cases b : enable x with
  | true =>
    have q := LampLag.fit (x:=x) ⟨h,b⟩
    have e := congrArg (fun n : Nat => n.testBit (x/2^2%lanes)) Batch.enabled
    dsimp only at e
    rw [Nat.testBit_and,Batch.hit_bit q l,p,Bool.true_and,LampLag.invert l,
      Batch.on_bit q l,Nat.zero_testBit,Bool.not_eq_false'] at e
    rw [schedule,b];exact e
  | false =>
    have q := Batch.fit h b
    have e := congrArg (fun n : Nat => n.testBit (x/2^2%lanes)) Batch.recovered
    dsimp only at e
    rw [Nat.testBit_and,Batch.hit_bit q l,p,Bool.true_and,LampLag.invert l,
      Batch.off_bit q l,Nat.zero_testBit,Bool.not_eq_false'] at e
    rw [schedule,b];exact e

theorem correct {x : Nat} (p : LampLag.Candidate x) : works x 4 (time x)=true := by
  have d := p.2
  simp only [LampLag.triple,Bool.and_eq_true,Bool.not_eq_true'] at d
  have q := every p.1.1 d.2
  have b : enable (Quick.next x)=true := (LampLag.active d.1.2).2
  rw [schedule,p.1.2,if_pos rfl] at q
  simp only [valid,b,beq_true,Bool.true_or,Bool.and_true,Bool.and_eq_true] at q
  simp only [works,success,LampLag.high,Bool.and_eq_true] at q ⊢
  obtain ⟨⟨⟨⟨⟨s,m⟩,g⟩,k⟩,w⟩,l⟩ := q
  exact ⟨s,⟨⟨m,g,k⟩,w⟩,l⟩

end Rule30.Quick.LampFifth
