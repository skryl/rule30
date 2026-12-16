import Rule30.PentaPivotFill

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}

def turn (x : Row) : Row := fun i => run x 52 (i-21)

theorem aligned (x : Row) : Recurrent.frame (Splice.entry x) 3=turn x := by
  funext i
  have h : Splice.entry x=fun j => run x 13 (j-3) := by
    funext j
    change run x 13 (j+3-6)=_
    congr 1 <;> omega
  rw [h];unfold Recurrent.frame turn
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem apply (h : Held x (deck b y) s) : Held (turn x) y (action b s) := by
  have t := certify h false
  rw [Bool.xor_false,physical h,aligned] at t
  exact t

theorem latch (h : Held x (deck b y) s) :
    x (-1)=b ∧ run x 13 (-4)=flag b s ∧
    Has (run x 13) (-22) 19 (key (flag b s)) := by
  obtain ⟨k,_⟩ := readied (Dense.shielded (q:=Five.code b)
    ((show ∀u : Bool,Dense.safe (Five.code u)=true by decide +kernel) b)) h.base
  have g := present h (flag b s)
  rw [physical h] at g
  have v := (readied (Dense.shielded (safe (flag b s))) g).1
  refine ⟨(k 18 (by change 18<19;decide)).symm.trans (by cases b <;> rfl),query h,?_⟩
  intro i l
  change Has (Splice.entry x) (-19) 19 (key (flag b s)) at v
  rw [v i l,Splice.entry,Recurrent.frame]
  congr 1 <;> omega

def flip (x : Row) : Row := fun j => run (Splice.edit x (!run x 13 (-4))) 39 (j-21)

theorem causal (h : Held x (deck b y) s) :
    Held (flip x) y (changed b s) := by
  have t := certify h true
  rw [Bool.xor_true,pivot,←(latch h).2.1,Splice.identify] at t
  have k (u : Row) : Recurrent.frame (fun j => u (j-3)) 3=fun j => run u 39 (j-21) := by
    funext j
    rw [Recurrent.frame,Recurrent.translate]
    congr 1 <;> omega
  rw [k] at t
  exact t

end Rule30.Penta.Pivot
