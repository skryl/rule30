import Rule30.TwoRenewPipelineGate
import Rule30.TwoRenewLiteral

/-!
The arithmetic takes place at the next consecutive Rule 30 sites.
The signed output is literally the left input to the DECJZ update.
-/
namespace Rule30.Two.Renewal.Pipeline
open Feedback.Five Feedback Recurrent Control Packet Routing.Op
open Rule30.Plan.Packed (join)
open Binary (Mode active)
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

private def bits (low d : Bool) (s : State) (e b : Bool) : Prop :=
  let v := evolve (raw low d s) 3
  v.testBit 18=e ∧ (v.testBit 19 || v.testBit 20)=b

private theorem low_bit (c d : Bool) : bits true d (sign c) (!d) true := by
  unfold bits
  decide +revert +kernel

private theorem high_bit (d : Bool) (m : Mode) :
    bits false d (label m) (d ^^ active m) (spill m) := by
  unfold bits
  cases m <;> decide +revert +kernel

theorem consume (x : Row) :
    run x 4 3=(run x 3 2 ^^ (run x 3 3 || run x 3 4)) := rfl

private theorem tapped {e b : Bool} (h : (gate low d).Live x y s) (q : bits low d s e b) :
    x (-1)=d ∧ run x 3 2=e ∧ (run x 3 3 || run x 3 4)=b ∧ run x 4 3=(e ^^ b) := by
  have r := (word h).after (m:=21) 3 (by decide)
  have a : run x 3 2=e := (r 18 (by decide)).symm.trans q.1
  have v : (run x 3 3 || run x 3 4)=b := by
    have g := q.2
    rw [r 19 (by decide),r 20 (by decide)] at g
    exact g
  exact ⟨(wire h).1,a,v,by rw [consume,a,v]⟩

theorem unit (h : (gate true d).Live x y (sign c)) :
    x (-1)=d ∧ run x 3 2=(!d) ∧ (run x 3 3 || run x 3 4)=true ∧ run x 4 3=d := by
  have t := tapped h (low_bit c d)
  rw [show ((!d) ^^ true)=d by cases d <;> decide] at t
  exact t

theorem higher (h : (gate false d).Live x y (label m)) :
    x (-1)=d ∧ run x 3 2=(d ^^ active m) ∧
      (run x 3 3 || run x 3 4)=spill m ∧ run x 4 3=((d ^^ active m) ^^ spill m) :=
  tapped h (high_bit d m)

end Rule30.Two.Renewal.Pipeline
