import Rule30.TwoReachRegisterStock
import Rule30.RecurrentWrite

/-!
A causal test at any register boundary. Only the raw low bit is
flipped. The following two turns absorb that edit if the carried
high bit is clear and reverse the logical low bit otherwise.
-/
namespace Rule30.Two.Reach.Register
open Feedback.Control
open Feedback.Five (Device packet)
open Routing.Op (LeftEq)
open Recurrent (frame frame_add toggle)

def swap (s : Reg) : Reg := [0,1,3,2][s.val]!

theorem controlled (s : Reg) :
    (swap s).val.testBit 1=s.val.testBit 1 ∧
    (swap s).val.testBit 0=(s.val.testBit 0 ^^ s.val.testBit 1) := by
  decide +revert +kernel

private def plans (s : Reg) : Dense.Steps := [
  [(6,"13333"),(9,"31333")],
  [(9,"13333"),(8,"13333")],
  [(10,"31333"),(10,"33313")],
  [(8,"13333"),(10,"31333")]][s.val]!

private theorem marked (s : Reg) :
    Feedback.Five.check (marker.action (encode (swap s))) marker.tape (plans s)
      8 (packet (encode s) ^^^ (1 <<< 7))=true := by
  decide +revert +kernel

theorem Ready.rejoin {p : Program} {i : Nat} {s : Reg} {x : Row} (h : Ready p i s x) :
    Ready p (i+1) ((p i).step (swap s)) (frame (toggle x 7) (p i).length) := by
  have u : (marker.seq (p i).core).Live x (supply p (i+1)) (encode s) :=
    ⟨h.base.trans (next p i),h.data⟩
  have base : LeftEq (toggle x 7)
      (Dense.load marker.tape (Dense.load (p i).core.tape (supply p (i+1)))) :=
    fun j hi => (if_neg (by omega : j≠7)).trans (u.split.1.base j hi)
  have data := Recurrent.changed h.data 7
  rw [show (0:Int)+↑(7:Nat)=7 by rfl] at data
  have b := Feedback.Five.run_all marker.safe base data (marked s)
  have c := (p i).core.run b
  have step := (p i).act (swap s)
  rw [Instruction.device,Device.apply_seq] at step
  rw [step,←frame_add,show marker.tape.length+(p i).core.tape.length=(p i).length from
    (Device.cost_seq marker (p i).core).symm.trans (p i).cost] at c
  exact c

def edited (p : Program) (s : Reg) (i : Nat) :=
  toggle (run (input p s) (tick p i)) (origin p i+7)

theorem single (p : Program) (s : Reg) (i : Nat) (j : Int) :
    edited p s i j≠run (input p s) (tick p i) j ↔ j=origin p i+7 :=
  Recurrent.toggle_one _ _ _

def resume (p : Program) (s : Reg) (i : Nat) :=
  state (fun j => p (i+j)) (swap (state p s i))

def later (p : Program) (s : Reg) (i m : Nat) : Row := fun j =>
  run (edited p s i) (tick p (i+m)-tick p i) (origin p (i+m)+j)

private theorem offset (p : Program) (s : Reg) (i m : Nat) :
    later p s i m=frame (toggle (frame (input p s) (turns p i)) 7)
      (turns p (i+m)-turns p i) := by
  have a : toggle (frame (input p s) (turns p i)) 7=
      fun j => edited p s i (j-6*turns p i) := by
    funext j
    rw [edited,toggle,toggle,frame,origin,tick]
    by_cases q : j=7
    · rw [if_pos q,if_pos (by omega)]
    rw [if_neg q,if_neg (by omega)]
  have b := increasing p (show i≤i+m by omega)
  rw [a]
  funext j
  rw [later,frame,Recurrent.translate,origin,tick,tick]
  congr 1 <;> omega

theorem rejoins (p : Program) (s : Reg) (i m : Nat) :
    Ready p (i+(m+1)) (resume p s i (m+1)) (later p s i (m+1)) := by
  rw [offset]
  unfold resume
  induction m with
  | zero =>
    rw [state,show i+0=i by omega,state,turns,Nat.add_sub_cancel_left]
    exact (steps p s i).rejoin
  | succ m ih =>
    have b := increasing p (show i≤i+(m+1) by omega)
    rw [state,show i+(m+1+1)=i+(m+1)+1 by omega,turns,
      show turns p (i+(m+1))+(p (i+(m+1))).length-turns p i=
        turns p (i+(m+1))-turns p i+(p (i+(m+1))).length by omega,frame_add]
    exact ih.advance

theorem future (p : Program) (s : Reg) (i m : Nat) :
    let u := resume p s i (m+1)
    later p s i (m+1) 7=u.val.testBit 0 ∧ later p s i (m+1) 4=u.val.testBit 1 ∧
    later p s i (m+1) 5=decide (u≠0) :=
  (rejoins p s i m).bits

end Rule30.Two.Reach.Register
