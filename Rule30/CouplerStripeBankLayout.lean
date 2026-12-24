import Rule30.CouplerStripeBankPair
import Rule30.CouplerStripeBankRegister

/-! The independent block encoder agrees everywhere with the time-shifted light cones. The first high is the launch signal for reading. A silent copy has only one initial high east of the data. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def occupies (z i : Int) := z-30≤i ∧ i≤z+1
instance (z i : Int) : Decidable (occupies z i) := by unfold occupies;infer_instance

def encode (w a b : Nat) (y : Row) : Row := fun i =>
  if i<10 then y i else
  if i=10 then true else
  if occupies (left w a) i then (bits false).testBit (i-(left w a-30)).toNat else
  if occupies (right w b) i then (bits true).testBit (i-(right w b-30)).toNat else false

variable {w : Nat}

private theorem recover {x : Row} {z i : Int} {v : Nat} (h : Packet.Has x (z-30) 32 v)
    (e : occupies z i) : v.testBit (i-(z-30)).toNat=x i := by
  unfold occupies at e
  rw [h _ (by omega),show z-30+↑(i-(z-30)).toNat=i by omega]

theorem layout (p : 2≤w) (a b : Nat) (y : Row) :
    encode w a b y=setup w (2*a) (2*b+1) y := by
  funext i
  rw [encode]
  by_cases h : i<10
  · rw [if_pos h,setup,free _ _ _ h]
  rw [if_neg h]
  by_cases v : i=10
  · rw [if_pos v,v]
    have c := stamp w (2*a) (2*b+1)
    have n : 0<alarm w (2*a) (2*b+1) := by
      unfold visit period at c
      rw [Nat.mul_succ] at c
      have g := Nat.two_pow_pos w
      omega
    have f := (fire w (2*a) (2*b+1) y).waiting 0 n
    rw [ports,Stripe.atZero] at f
    exact (Prod.mk.inj f).1.symm
  rw [if_neg v,setup,join,if_neg h]
  by_cases s : occupies (left w a) i
  · rw [if_pos s]
    exact recover (source p a b) s
  rw [if_neg s]
  by_cases g : occupies (right w b) i
  · rw [if_pos g]
    exact recover (guard p a b) g
  rw [if_neg g]
  exact (outside w a b i (by omega) s g).symm

theorem silentCell (w q : Nat) (y : Row) (i : Int) (l : range w i) :
    ray (idle y) (visit w q) i=y i := returnCell y w q i l

theorem absent (y : Row) (t : Nat) :
    ray (idle y) t 11=false := still y t 11 (by decide)

end Rule30.WriteChain.Bank
