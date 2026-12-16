import Std

/-! Six nonnegative registers packed as exponents of fixed primes. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
set_option Elab.async false
set_option maxHeartbeats 1000000

def pack (p x y i s t : Nat) := 7^p*11^x*13^y*2^i*3^s*5^t

theorem P (p x y i s t : Nat) :
    pack (p+1) x y i s t=7*pack p x y i s t := by
  simp only [pack,Nat.pow_succ]
  ac_rfl

theorem X (p x y i s t : Nat) :
    pack p (x+1) y i s t=11*pack p x y i s t := by
  simp only [pack,Nat.pow_succ]
  ac_rfl

theorem Y (p x y i s t : Nat) :
    pack p x (y+1) i s t=13*pack p x y i s t := by
  simp only [pack,Nat.pow_succ]
  ac_rfl

theorem I (p x y i s t : Nat) :
    pack p x y (i+1) s t=2*pack p x y i s t := by
  simp only [pack,Nat.pow_succ]
  ac_rfl

theorem S (p x y i s t : Nat) :
    pack p x y i (s+1) t=3*pack p x y i s t := by
  simp only [pack,Nat.pow_succ]
  ac_rfl

theorem T (p x y i s t : Nat) :
    pack p x y i s (t+1)=5*pack p x y i s t := by
  simp only [pack,Nat.pow_succ]
  ac_rfl

end Rule30.DoubleRelay.Bobbin.Universal
