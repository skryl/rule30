import Rule30.TwoFeedbackCrossMachine

/-!
Both values of the live program bit and both low values of Y
may be supplied without changing a single command-tape site.
The closed run needs no interventions.
-/
namespace Rule30.Two.Feedback.Control.Cross
open Wall (detector)
open Branch (level initial value)

variable {Q : Type} (p : Course Q) (q : Q)

def seed (w : Program) (l : Level) (d : Nat) : Row := fun i =>
  if i<0 then strip w d i else if i<102 then (Recurrent.word (phase l)).testBit i.toNat else false

theorem compiled (w : Program) (l : Level) : Ready (seed w l (delay w)) w l (delay w) := by
  refine ⟨⟨fun _ hi => if_pos hi,?_⟩,clears _⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

def words (x y : Nat) := trace p q x (y-1)
def padding (x y : Nat) := delay (words p q x y)
def extent (x y : Nat) := distance (words p q x y) (padding p q x y)

def row (v : List Bool) :=
  let (x,y,b) := Feedback.args v
  let w := words p q x y
  board (seed w (level y b) (delay w)) w (delay w)

def total (v : List Bool) := extent p q (Feedback.args v).1 (Feedback.args v).2.1

def encoding := patch Parity.period (fun v => -66*↑(total p q v))
  (fun v => 72*total p q v+102) (row p q)

theorem encoding_row (v : List Bool) : (encoding p q).row v=row p q v := by
  apply patched
  · intro i hi
    let x := (Feedback.args v).1
    let y := (Feedback.args v).2.1
    let b := (Feedback.args v).2.2
    let w := words p q x y
    let k := total p q v
    let j := (-66*(k:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      have p : ∀ n : Fin Parity.period.bits.length,
          Parity.period.bits.get n=decide (n.val=0) := by decide
      exact p ⟨_,Nat.mod_lt j Parity.period.positive⟩
    change i< -66*k at hi
    change Parity.period.read j=seed w (level y b) (delay w) (i-6*k)
    have u : Pad.Fixed (strip w (delay w)) k := fixed _ _
    rw [e,seed,if_pos (by omega),u _ (by omega),Wall.stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change seed _ _ _ (i-6*↑(total p q v))=false
    rw [seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x y : Nat) (b : Bool) :
    (encoding p q).row (Feedback.input x y b)=
      board (seed (words p q x y) (level y b) (padding p q x y)) (words p q x y) (padding p q x y) := by
  rw [encoding_row,row,Feedback.args_input]
  rfl

theorem independent (x y z : Nat) (b c : Bool) (a : y-1=z-1) (i : Int) (h : i<6*↑(extent p q x y)) :
    (encoding p q).row (Feedback.input x y b) i=(encoding p q).row (Feedback.input x z c) i := by
  rw [launch,launch]
  unfold board Wall.place padding words
  unfold extent padding words at h
  rw [← a,seed,seed,if_pos (by omega),if_pos (by omega)]

theorem init (b : Bool) (x y : Nat) :
    (simulation p).Rel (source q b x y) ((encoding p q).row (Feedback.input x y b)) := by
  rw [launch]
  have u : View p (source q (high (level y b)) x (value (y-1) (level y b)))
      (board (seed (words p q x y) (level y b) (padding p q x y)) (words p q x y) (padding p q x y)) :=
    View.launch (compiled _ _) (initial y b).1
  rw [(initial y b).2.1,(initial y b).2.2] at u
  exact u

theorem correct (b : Bool) (x y : Nat) :
    Halts (Two.step (program p)) (stopped (program p)) (source q b x y) ↔
      detector.eventually ((encoding p q).row (Feedback.input x y b)) := (simulation p).correct (init p q b x y)

theorem pulse (b : Bool) (x y t : Nat) :
    detector.fires (run ((encoding p q).row (Feedback.input x y b)) t) ↔
      t=13*extent p q x y+4 ∧ accepts p q b y x=true := by
  rw [launch]
  have g := alarm p (q:=q) (x:=x) (h:=y-1) (compiled _ (level y b)) (initial y b).1 t
  rw [(initial y b).2.1,(initial y b).2.2] at g
  exact g

theorem classification (b : Bool) (x y : Nat) :
    Halts (Two.step (program p)) (stopped (program p)) (source q b x y) ↔ accepts p q b y x=true := by
  rw [correct]
  simp only [Detector.eventually,pulse,exists_eq_left]

end Rule30.Two.Feedback.Control.Cross
