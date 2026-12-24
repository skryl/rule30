import Rule30.BobbinLogicDepthCarryQuiet

/-! The enable and two comparison bits return in two ticks. The fourth bit receives a controlled XOR and is used again on the next round. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def gate (u x y : Bool) := u && (x == y)

def advance (u x y z : Bool) : Nat → Bool
  | 0 => z
  | k+1 => advance u x y z k ^^ gate u x y

structure Has (r : Row) (t d : Nat) (u x y z : Bool) : Prop where
  enable : cell r t (d+1)=u
  drive : cell r t (d+2)=x
  compare : cell r t (d+3)=y
  old : cell r t (d+4)=z

def Flip (r : Row) (t d : Nat) (u x y z : Bool) :=
  Has r (t+1) d u (x ^^ u) (y ^^ (x || u)) (z ^^ (y || x))

variable {r : Row} {t d : Nat} {u x y z : Bool}

/-- Both ticks of the local controlled operation use ordinary Rule 30. -/
theorem launch (b : Blank r t d) (h : Has r t d u x y z) : Flip r t d u x y z := by
  obtain ⟨a,e,c⟩ := b
  constructor
  · rw [Range.left _ _ _ a,h.enable,e,c];simp
  · rw [localStep r t d,h.drive,h.enable,e];simp
  · rw [localStep r t (d+1),h.compare,h.drive,h.enable]
  rw [localStep r t (d+2),h.old,h.compare,h.drive]

theorem pair (b : Blank r t d) (c : Blank r (t+1) d) (h : Has r t d u x y z) :
    Flip r t d u x y z ∧ Has r (t+2) d u x y (z ^^ gate u x y) := by
  have m := launch b h
  have e := launch c m
  refine ⟨m,?_⟩
  unfold Flip at e
  have table : ∀u x y z : Bool,((x ^^ u) ^^ u)=x ∧
      ((y ^^ (x || u)) ^^ ((x ^^ u) || u))=y ∧
      ((z ^^ (y || x)) ^^ ((y ^^ (x || u)) || (x ^^ u)))=(z ^^ gate u x y) := by
    decide
  obtain ⟨f,g,k⟩ := table u x y z
  rw [f,g,k] at e
  exact e

def Chain (r : Row) (t d k : Nat) (u x y z : Bool) :=
  ∀i : Nat,i<k →
    let s := t+2*i
    Has r s d u x y (advance u x y z i) ∧
    Flip r s d u x y (advance u x y z i) ∧
    Has r (s+2) d u x y (advance u x y z (i+1))

theorem repeated (k : Nat) (b : ∀i : Nat,i<2*k → Blank r (t+i) d)
    (h : Has r t d u x y z) : Chain r t d k u x y z := by
  intro i l
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,advance]
    exact ⟨h,pair (b 0 (by omega)) (b 1 (by omega)) h⟩
  | succ i ih =>
    have a := (ih (by omega)).2.2
    rw [show t+2*i+2=t+2*(i+1) by omega] at a
    have c := b (2*(i+1)+1) (by omega)
    rw [←Nat.add_assoc] at c
    exact ⟨a,pair (b _ (by omega)) c a⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
