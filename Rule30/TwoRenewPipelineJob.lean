import Rule30.TwoRenewPipelineView
import Rule30.TwoRenewBinaryNext

/-!
Both arithmetic words and the terminal packet on one ordinary binary
operand. A fixed zero extension allows a positive carry.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode initial last credit debt Word number amount outcome result high_finish)
open Feedback.Five Feedback Recurrent
open Control hiding Word

def issue (d : Bool) (w : Word) := (gate true d).seq (serial (w++[false]))

def Active (x y : Row) (d : Bool) (w : Word) (c : Bool) :=
  (issue d w).Live x y (sign c)

def signed (d : Bool) (w : Word) (c : Bool) :=
  (!d)::transform (w++[false]) (initial c d)

theorem duration (d : Bool) (w : Word) : (issue d w).cost=4+8*(w.length+1) := by
  rw [issue,Device.cost_seq,cost,List.length_append]
  rfl

theorem action (d : Bool) (w : Word) (c : Bool) :
    (issue d w).action (sign c)=label (outcome d w c) := by
  rw [issue,Device.apply_seq,low_step,act,high_finish]
  rfl

variable {x y : Row} {d c : Bool} {w : Word}

theorem Active.start (h : Active x y d w c) :
    (gate true d).Live x (Dense.load (serial (w++[false])).tape y) (sign c) :=
  (Device.Live.split (d:=gate true d) (e:=serial (w++[false])) h).1

theorem Active.scan (h : Active x y d w c) :
    Scan (frame x 4) y (w++[false]) (initial c d) := by
  have r := (Device.Live.split (d:=gate true d) (e:=serial (w++[false])) h).2
  rw [low_step] at r
  exact r

theorem Active.read (h : Active x y d w c) :
    x (-1)::sample (frame x 4) (w.length+1) 0 (-1)=d::(w++[false]) ∧
    (watch x w.length).first=signed d w c ∧
    View.Live (watch x w.length) y (outcome d w c) := by
  obtain ⟨a,b,_,e⟩ := unit h.start
  have t := h.scan.read
  rw [List.length_append,List.length_singleton,spill_first] at t
  have g := h.scan.resume
  have r := borrow_eq c d (w++[false])
  rw [List.length_append,List.length_singleton,high_finish] at g
  rw [high_finish] at r
  dsimp only [watch]
  refine ⟨by rw [a,t.1],?_,?_,?_,?_⟩
  · rw [signed,b,t.2.1]
  · dsimp only [watch]
    rw [e,t.2.2,b,t.2.1,difference]
  · dsimp only [watch,outcome]
    exact g
  dsimp only [watch]
  rw [b,t.2.1]
  exact r

theorem final_pins (d : Bool) (w : Word) (c : Bool) :
    credit (outcome d w c)=false ∧
    debt (outcome d w c)=(c && decide (amount d w=0)) := by
  have e : ∀ m, debt m=(packet (Binary.label m)).testBit 2 := by intro m;cases m <;> rfl
  refine ⟨?_,(e _).trans (Binary.decide_zero d w c).2.1⟩
  unfold outcome Binary.finish
  split
  · cases initial c d <;> rfl
  rfl

theorem signed_value (d : Bool) (w : Word) (c : Bool) :
    (if debt (outcome d w c) then 0 else number (signed d w c))=result (amount d w) c := by
  have a : (!d).toNat+c.toNat+2*(credit (initial c d)).toNat=
      d.toNat+(!c).toNat+2*(debt (initial c d)).toNat := by
    clear w;decide +revert +kernel
  have r := balance (w++[false]) (initial c d)
  obtain ⟨p,q⟩ := final_pins d w c
  rw [high_finish,←outcome,p,q,Binary.leading] at r
  rw [signed,number,q,Binary.result]
  cases c <;> by_cases h : amount d w=0 <;> simp [h] at a r ⊢ <;> unfold Binary.amount at * <;> omega

theorem Active.value (h : Active x y d w c) :
    (watch x w.length).amount=result (amount d w) c := by
  obtain ⟨_,p,q⟩ := h.read
  rw [View.amount,q.underflow,p,signed_value]

end Rule30.Two.Renewal.Pipeline
