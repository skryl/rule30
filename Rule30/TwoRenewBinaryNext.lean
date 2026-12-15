import Rule30.TwoRenewBinaryResume

/-!
The zero classification at the end of one update selects the sign
of another. Both operands use ordinary binary, least significant
bit first, without auxiliary bits that depend on the command.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control

structure Operand where
  low : Bool
  high : Word
deriving DecidableEq, Repr

def Operand.num (a : Operand) := amount a.low a.high
def Operand.literal (n k : Nat) : Operand := ⟨digit n,bits (n/2) k⟩

theorem Operand.exact {n k : Nat} (h : n/2<2^k) : (literal n k).num=n := by
  rw [num,literal,amount,number_bits h,split]

def judge : Device where
  tape := [26522,140453]
  action s := [0,0,0,0,4][s.val]!
  safe := by decide +kernel
  run := by
    intro x y s h
    let plan : State → Dense.Steps := fun a =>
      [[(8,"33133"),(10,"31333")],
       [(9,"13333"),(11,"33313")],
       [(7,"13333"),(8,"33313")],
       [(8,"1313131"),(8,"33313")],
       [(9,"31333"),(8,"13333")]][a.val]!
    have ok : Five.check ([0,0,0,0,4][s.val]!) [26522,140453] (plan s) 8
        (packet s)=true := by clear h x y;revert s;decide +kernel
    exact Five.run_all (by decide +kernel) h.base h.data ok

theorem judge_action (a : Operand) (c : Bool) :
    judge.action (label (outcome a.low a.high c))=0 ↔ result a.num c=0 := by
  have e := (decide_zero a.low a.high c).1
  have h : ∀ m, judge.action (label m)=0 ↔ (!(packet (label m)).testBit 7)=true := by
    intro m;cases m <;> decide
  rw [h,e,decide_eq_true_eq]
  rfl

def follow (a : Operand) := relay.seq ((issue a.low a.high).seq judge)

theorem cost_follow (a : Operand) : (follow a).cost=14+7*a.high.length := by
  rw [follow,Device.cost_seq,Device.cost_seq,duration,
    show relay.cost=2 from rfl,show judge.cost=2 from rfl]
  omega

def select (c d : Bool) (w : Word) := decide (result (amount d w) c=0)

theorem follows (a : Operand) (c d : Bool) (w : Word) :
    (follow a).action (label (outcome d w c))=0 ↔
      select c d w=true ∧ a.num≤1 := by
  rw [follow,Device.apply_seq,(decide_zero d w c).2.2,Device.apply_seq,action,judge_action,
    ←select,result]
  cases select c d w <;> simp <;> omega

def Reads (a : Operand) (x : Row) (c : Bool) :=
  before x a.high.length=a.num ∧ value x a.high.length=result a.num c ∧
    zero x a.high.length=decide (value x a.high.length=0)

theorem second {a : Operand} {c d : Bool} {w : Word} {x y : Row}
    (h : (follow a).Live x y (label (outcome d w c))) :
    Reads a (frame x 2) (select c d w) := by
  have r := (Device.Live.split (d:=relay) (e:=(issue a.low a.high).seq judge) h).2
  rw [(decide_zero d w c).2.2] at r
  have v : Active (frame x 2) (Dense.load judge.tape y) a.low a.high (select c d w) :=
    (Device.Live.split (d:=issue a.low a.high) (e:=judge) r).1
  obtain ⟨m,n,l,_⟩ := v.read
  exact ⟨m,n,l⟩

theorem Reads.change {a : Operand} {x y : Row} {c d : Bool}
    (h : Reads a x c) (e : Reads a y d) :
    before x a.high.length=before y a.high.length ∧
    (value x a.high.length≠value y a.high.length ↔ c≠d) := by
  rw [h.1,e.1,h.2.1,e.2.1,result,result]
  cases c <;> cases d <;> simp <;> omega

end Rule30.Two.Renewal.Binary
