import Rule30.GridRevisitClockRailParityArithmetic
import Rule30.GridRevisitClockRailParityInc
import Rule30.GridRevisitClockRailParityDec
import Rule30.GridRevisitClockRailParityHold
import Rule30.GridRevisitClockRailParityToggle
import Rule30.GridRevisitClockRailParityRaiseOdd
import Rule30.GridRevisitClockRailParityRaiseEven
import Rule30.GridRevisitClockRailParityLowerOdd
import Rule30.GridRevisitClockRailParityLowerEven

/-!
The same amount of clock time passes for every operation. The
incoming marker and the program word jointly decide the gain,
including the carry or borrow. Arbitrary continuations are allowed.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

theorem transport (o : Op) (b : Bool) : Transport o b := by
  cases o <;> cases b
  · exact Inc.Odd.works
  · exact Inc.Even.works
  · exact Dec.Odd.works
  · exact Dec.Even.works
  · exact Hold.Odd.works
  · exact Hold.Even.works
  · exact Toggle.Odd.works
  · exact Toggle.Even.works
  · exact RaiseOdd.Odd.works
  · exact RaiseOdd.Even.works
  · exact RaiseEven.Odd.works
  · exact RaiseEven.Even.works
  · exact LowerOdd.Odd.works
  · exact LowerOdd.Even.works
  · exact LowerEven.Odd.works
  · exact LowerEven.Even.works

def page (o : Op) (s : Tape) := Guard.pad o.bits 905 43 s

def code : List Op → Tape → Tape
  | [],s => s
  | o::v,s => page o (code v s)

def Active (x : Tape) (n i : Nat) (s : Tape) :=
  2≤n ∧ Primed x n pulse (15*(i/2)) (Turn.lead (even i)) ∧ drop x n=s

variable {x s : Tape} {i n : Nat} {v : List Op} {o : Op}

theorem next (g : Active x n i (page o s)) (h : o.ok i) :
    Active (steps x 645) (n+905) (o.eval i) s := by
  obtain ⟨l,u,d⟩ := g
  have w : Window x n 905 o.bits.testBit := fun j hj => (congrFun d j).trans (if_pos hj)
  have r := transport o _ l u w
  obtain ⟨a,b⟩ := account o i h
  rw [a,b] at r
  exact ⟨by omega,Guard.continueAt (w:=o.bits) (by decide) d r⟩

theorem execute (g : Active x n i (code v s)) (h : Safe i v) :
    Active (steps x (645*v.length)) (n+905*v.length) (value i v) s := by
  induction v generalizing x n i with
  | nil => exact g
  | cons o v ih =>
    rw [Safe] at h
    have r := ih (next (o:=o) (s:=code v s) g h.1) h.2
    rw [←steps_add] at r
    rw [value,List.length_cons,show 645*(v.length+1)=645+645*v.length by omega,
      show n+905*(v.length+1)=n+905+905*v.length by omega]
    exact r

theorem code_stock (v : List Op) : code v Race.tail=stock v := by
  induction v with
  | nil => rfl
  | cons o v ih =>
    rw [code,ih,page,Guard.pad,Guard.Stable.repeatable (locked v)]
    rfl

theorem handoff (v w : List Op) (s : Tape) :
    code (v++w) s=code v (code w s) := by
  induction v with
  | nil => rfl
  | cons o v ih => rw [List.cons_append,code,ih,code]

theorem literal (o : Op) (v : List Op) :
    Repeat.unscan (pulse.take 4) (stock (o::v))=
      Rec.concat (Repeat.unscan (pulse.take 4) o.bits.testBit) 905
        (Repeat.unscan (pulse.take 4) (stock v)) := by
  rw [stock,lay,Guard.Stable.unpack (Guard.Stable.part (stable o) 4)]

end Rule30.Grid.Revisit.ClockRail.Parity
