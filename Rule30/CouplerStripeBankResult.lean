import Rule30.CouplerStripeBankLayout
import Rule30.CouplerStripeBankEcho

/-! The physical marker and every output on the same Rule 30 trajectory. At the tick after the first high, the comparison, control, target and all other register bits are literal cells. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def count (a b : Nat) := min (2*a) (2*b+1)
def endAt (w a b : Nat) := visit w (count a b+1)
def test (a b : Nat) := decide (a≤b)

theorem order (a b : Nat) :
    Duplex.order (2*a) (2*b+1)=(test a b,!test a b) := by
  apply Prod.ext <;> rw [Bool.eq_iff_iff] <;> simp [test,Duplex.order] <;> omega

structure Answer (x y : Row) (w a b : Nat) : Prop where
  signal : ∀t<endAt w a b,run x t (↑t+11)=true ↔ t+1=endAt w a b
  earlier : ∀q≤count a b,∀i,range w i → ray x (visit w q) i=y i
  copy : ports x (endAt w a b)=(test a b,test a b)
  target : ray x (endAt w a b) 8=(y 8 ^^ (test a b && y 9))
  stable : ∀i,range w i → i≠8 → ray x (endAt w a b) i=y i

variable {w : Nat}

theorem result (p : 2≤w) (a b : Nat) (y : Row) :
    Answer (encode w a b y) y w a b := by
  rw [layout p]
  have e : alarm w (2*a) (2*b+1)+1=endAt w a b := stamp _ _ _
  have h := fire w (2*a) (2*b+1) y
  have g := payload w (2*a) (2*b+1) p y
  have v : decide (2*a≤2*b+1)=test a b := (Prod.mk.inj (order a b)).1
  dsimp only at g
  rw [v] at g
  refine ⟨?_,fun q l i z => earlier _ _ _ _ q l i z,?_,g.2.1,g.2.2⟩
  · intro t l
    rw [Int.add_comm]
    exact (h.unique t (by omega)).trans (by omega)
  rw [←e,h.read,order]
  simp

theorem actual (p : 2≤w) (a b : Nat) (y : Row) :
    let t := endAt w a b
    let r := run (encode w a b y) t
    r (↑t+10)=test a b ∧ r (↑t+9)=y 9 ∧
      r (↑t+8)=(y 8 ^^ (test a b && y 9)) := by
  have h := result p a b y
  dsimp only
  rw [Int.add_comm _ 10,Int.add_comm _ 9,Int.add_comm _ 8]
  exact ⟨(Prod.mk.inj h.copy).1,h.stable 9 (by unfold range;omega) (by decide),h.target⟩

theorem finite (p : 2≤w) (a b : Nat) (y : Row) (v : ∀i<(10:Int)-↑w,y i=false) :
    (∀i<(10:Int)-↑w,encode w a b y i=false) ∧
    Tail (encode w a b y) Stripe.blank ↑(extent w (2*a) (2*b+1)) := by
  rw [layout p]
  refine ⟨?_,ends _ _ _ _⟩
  intro i l
  rw [setup,free _ _ _ (by omega),v i l]

end Rule30.WriteChain.Bank
