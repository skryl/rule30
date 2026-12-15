import Rule30.TwoRenewBinaryGate
import Rule30.TwoRenewLiteral

/-!
Each operand bit is the literal at the right end of a command.
An edit there gives the opposite bit with the very same unread row.
The result at all high places has two consecutive physical observations.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control Packet Routing Routing.Op
open Rule30.Plan.Packed (join)
set_option Elab.async false

theorem valid (low b : Bool) : (Dense.cmd (code low b)).Safe := by
  have h := safe low b
  rw [codes,List.all_cons,Bool.and_eq_true] at h
  exact Dense.shielded h.1

private theorem literal (low : Bool) : Literal (code low) := by
  refine ⟨?_,valid low,?_,?_,?_⟩
  · cases low <;> constructor <;> decide +kernel
  all_goals cases low <;> decide +kernel

variable {x y : Row} {low d c : Bool} {s : State} {m : Mode}

theorem wire (a : (gate low d).Live x y s) :
    x (-1)=d ∧ (gate low (!d)).Live (toggle x (-1)) y s :=
  (literal low).edit (y:=Dense.load (rest low) y) (d:=d) a

def raw (low d : Bool) (s : State) := join 1 19 (code low d) (packet s)

theorem word (h : (gate low d).Live x y s) :
    Has x (-19) 27 (raw low d s) := by
  have l : Has x (-19) 19 (code low d) :=
    (readied (valid low d) (y:=Dense.load (rest low) y) h.base).1
  exact l.append h.data

private theorem unit_bit (c d : Bool) :
    (evolve (raw true d (sign c)) 4).testBit 18=(!d) := by decide +revert +kernel

private theorem high_bit (m : Mode) (d : Bool) :
    (evolve (raw false d (label m)) 3).testBit 18=(d ^^ active m) ∧
    (evolve (raw false d (label m)) 4).testBit 16=(d ^^ active m) := by
  cases m <;> decide +revert +kernel

theorem unit (h : (gate true d).Live x y (sign c)) :
    x (-1)=d ∧ run x 4 3=(!d) :=
  ⟨(wire h).1,((word h).after (m:=19) 4 (by decide) 18 (by decide)).symm.trans (unit_bit c d)⟩

theorem higher (h : (gate false d).Live x y (label m)) :
    x (-1)=d ∧ run x 3 2=(d ^^ active m) ∧ run x 4 1=(d ^^ active m) :=
  ⟨(wire h).1,
    ((word h).after (m:=19) 3 (by decide) 18 (by decide)).symm.trans (high_bit m d).1,
    ((word h).after (m:=17) 4 (by decide) 16 (by decide)).symm.trans (high_bit m d).2⟩

end Rule30.Two.Renewal.Binary
