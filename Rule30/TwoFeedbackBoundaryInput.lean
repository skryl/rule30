import Rule30.TwoFeedbackBoundarySimulation

/-!
One fixed encoding for all pairs of naturals. The left background
is alternating and the right is blank. The unary excess in Y
selects how many top tokens are loaded. The bottom four values
all have the same tape and differ only in the 102-cell packet.
-/
namespace Rule30.Two.Feedback.Control.Boundary
open Recurrent Recurrent.Line Wall

variable {Q : Type} (p : Schedule Q) (q : Q)

def input (x y : Nat) := Feedback.input x y false

def words (x y : Nat) := trace p q x (y-3)
def padding (x y : Nat) := delay (words p q x y)
def extent (x y : Nat) := distance (words p q x y) (padding p q x y)

def row (v : List Bool) :=
  let (x,y,_) := Feedback.args v
  let w := words p q x y
  board (seed w (cap y) (delay w)) w (delay w)

def total (v : List Bool) := extent p q (Feedback.args v).1 (Feedback.args v).2.1

def encoding := patch Parity.period (fun v => -66*↑(total p q v))
  (fun v => 72*total p q v+102) (row p q)

theorem encoding_row (v : List Bool) : (encoding p q).row v=row p q v := by
  apply patched
  · intro i hi
    let x := (Feedback.args v).1
    let y := (Feedback.args v).2.1
    let w := words p q x y
    let k := total p q v
    let j := (-66*(k:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      have p : ∀ n : Fin Parity.period.bits.length,
          Parity.period.bits.get n=decide (n.val=0) := by decide
      exact p ⟨_,Nat.mod_lt j Parity.period.positive⟩
    change i< -66*k at hi
    change Parity.period.read j=seed w (cap y) (delay w) (i-6*k)
    have u : Pad.Fixed (tape w (delay w)) k := fixed _ _
    rw [e,seed,if_pos (by omega),u _ (by omega),stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change seed _ _ _ (i-6*↑(total p q v))=false
    rw [seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x y : Nat) :
    (encoding p q).row (input x y)=
      board (seed (words p q x y) (cap y) (padding p q x y)) (words p q x y) (padding p q x y) := by
  rw [encoding_row,row,input,Feedback.args_input]
  rfl

theorem independent (x y z : Nat) (a : y≤3) (b : z≤3) (i : Int) (h : i<6*↑(extent p q x y)) :
    (encoding p q).row (input x y) i=(encoding p q).row (input x z) i := by
  rw [launch,launch]
  unfold board place padding words
  unfold extent padding words at h
  rw [show z-3=y-3 by omega,seed,seed,if_pos (by omega),if_pos (by omega)]

theorem init (x y : Nat) : (simulation p).Rel (source q x y) ((encoding p q).row (input x y)) := by
  rw [launch]
  have u : View p (source q x (value (y-3) (cap y)))
      (board (seed (words p q x y) (cap y) (padding p q x y)) (words p q x y) (padding p q x y)) :=
    View.launch (compiled _ _) (split_y y).1
  rw [(split_y y).2] at u
  exact u

theorem correct (x y : Nat) :
    Halts (Two.step (program p)) (stopped (program p)) (source q x y) ↔
      detector.eventually ((encoding p q).row (input x y)) := (simulation p).correct (init p q x y)

theorem pulse (x y t : Nat) :
    detector.fires (run ((encoding p q).row (input x y)) t) ↔
      t=13*extent p q x y+4 ∧ accepts p q y x=true := by
  rw [launch]
  have g := alarm p (q:=q) (x:=x) (h:=y-3) (compiled _ (cap y)) t
  rw [agrees p _ (split_y y).1,(split_y y).2] at g
  exact g

theorem classification (x y : Nat) :
    Halts (Two.step (program p)) (stopped (program p)) (source q x y) ↔ accepts p q y x=true := by
  rw [correct]
  simp only [Detector.eventually,pulse,exists_eq_left]

end Rule30.Two.Feedback.Control.Boundary
