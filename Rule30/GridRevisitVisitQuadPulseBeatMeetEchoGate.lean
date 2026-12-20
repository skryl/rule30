import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoStock

/-!
A decrement plate on ordinary rows. The residual count is emitted on the same orbit as an explicit high/low decision at the fourth tick after the readout cut.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
open Three (western)
open Ruler (frame)
open Twin.Stage

def Output (x : Row) (w i : Nat) (s : Tape) :=
  Train x w (4*(i-1)) (decide (0<i)) ∧
  drop (western x) w=suffix i s

variable {x : Row} {s : Tape} {w i : Nat}

theorem emit (e : 2≤w) (h : Reset.Stored x w (4*i)) (d : drop (western x) w=delay s) :
    Output (frame x 216) (w+278) i s := by
  let n := 600+96*i
  have v := view x n
  have p := (v.history e (u:=(stack (4*i)).reverse++fence)
    (by rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
        unfold n;omega)).mpr h
  have g := (v.tail (w:=w) (by omega)).trans d
  have q : Running (steps (crop x n) 216) (n+w+278) (4*(i-1)) (decide (0<i)) ∧
      drop (steps (crop x n) 216) (n+w+278)=suffix i s := by
    cases i with
    | zero => exact under (by omega) p g
    | succ i =>
      rw [decide_eq_true (by omega : 0<i+1),suffix,if_neg (by omega)]
      exact active (by omega) p g
  rw [Nat.add_assoc] at q
  have f : Future (steps (crop x n) 216) (n+(w+278))
      ((stack (4*(i-1))).reverse++Field.register (decide (0<i))) := by
    apply q.1.pulses.future.join
    rw [List.length_reverse,stack,train_size];exact q.1.mark.future
  have l : (Field.register (decide (0<i))).length≤12 := by
    cases decide (0<i) <;> decide
  refine ⟨((v.advance 216).history (by omega) ?_).mp f,?_⟩
  · rw [List.length_append,List.length_reverse,stack,train_size]
    unfold n;omega
  exact ((v.advance 216).tail (by unfold n;omega)).symm.trans q.2

theorem report (a : Output x w i s) : frame x 4 (2-↑w)=decide (0<i) := by
  have u : trit x w 4=if decide (0<i) then warm else cold := by
    have t := a.1
    cases i with
    | zero => exact t 4 (by decide)
    | succ i =>
      rw [decide_eq_true (by omega : 0<i+1),if_pos rfl]
      cases i with
      | zero => exact t 4 (by decide)
      | succ i =>
        rw [Train,show 4*(i+1+1-1)=4*i+4 by omega,stack,append_train,List.reverse_append,
          List.append_assoc] at t
        exact Meet.take t 4 (by decide)
  unfold trit Growth.triple at u
  cases a : frame x 4 (2-↑w) <;> cases b : frame x 4 (1-↑w) <;>
    cases c : decide (0<i) <;> simp [a,b,c] at u ⊢

theorem reset {c : Bool} (e : 2≤w) (h : Train x w i c)
    (d : drop (western x) w=Reset.setup s) :
    Reset.Stored (frame x 240) (w+354) i ∧ drop (western (frame x 240)) (w+354)=s := by
  let n := 600+24*i
  have v := view x n
  have l : (Field.register c).length≤12 := by cases c <;> decide
  have p := (v.history e (u:=(stack i).reverse++Field.register c)
    (by rw [List.length_append,List.length_reverse,stack,train_size];unfold n;omega)).mpr h
  obtain ⟨b,a⟩ := Live.split p
  rw [At,stack,train_size] at b
  rw [stack,train_size] at a
  have z : Running (crop x n) (n+w) i c := ⟨b,⟨a⟩⟩
  obtain ⟨f,u⟩ := Reset.convert (by omega) z ((v.tail (w:=w) (by omega)).trans d)
  rw [Nat.add_assoc] at f u
  refine ⟨((v.advance 240).history (by omega) ?_).mp f,?_⟩
  · rw [List.length_append,List.length_reverse,stack,train_size,show fence.length=26 by rfl]
    unfold n;omega
  exact ((v.advance 240).tail (by unfold n;omega)).symm.trans u

theorem renew (e : 2≤w) (a : Output x w (i+1) (Reset.setup s)) :
    Reset.Stored (frame x 240) (w+354) (4*i) ∧ drop (western (frame x 240)) (w+354)=s := by
  obtain ⟨h,d⟩ := a
  rw [suffix,if_neg (by omega)] at d
  exact reset e h d

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo

end Rule30.Grid.Revisit.Visit
