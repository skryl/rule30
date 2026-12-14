import Rule30.MotorLoopExample

/-! A third independent input can be the target of a controlled flip.
Check the low parts once. Every higher cell is free. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Triple

def input (a b c : Bool) (u : Nat) :=
  0x4ba2da2a24+a.toNat+2*b.toNat+2^28*c.toNat+2^84*u
def one (a b c : Bool) (u : Nat) := payload (input a b c u)
def twoWords (a b c : Bool) (u : Nat) := payload (one a b c u)
def gate (a b c : Bool) := c ^^ insert a b
def zero (a b c : Bool) := c ^^ (!(a || b))

theorem truncate {n x y : Nat} (h : x%2^(n+24)=y%2^(n+24)) :
    payload x%2^n=payload y%2^n := by
  rw [tail_rule,tail_rule]
  apply evolve_congr
  rw [show n+2*22=20+(n+24) by omega,Nat.pow_add,Nat.add_mod,
      Nat.mul_mod_mul_left,h,←Nat.mul_mod_mul_left,←Nat.add_mod]

theorem low {n x y : Nat} (k : Nat) (le : k≤n) (h : x%2^n=y%2^n) :
    x%2^k=y%2^k := bits_mod fun _ lt => mod_bits h (by omega)

theorem initial (a b c : Bool) (u : Nat) :
    input a b c u%2^84=input a b c 0%2^84 := by unfold input;omega

theorem one_low (a b c : Bool) (u : Nat) :
    one a b c u%2^60=one a b c 0%2^60 :=
  truncate (initial a b c u)

theorem two_low (a b c : Bool) (u : Nat) :
    twoWords a b c u%2^36=twoWords a b c 0%2^36 :=
  truncate (one_low a b c u)

theorem first_code (a b c : Bool) (u : Nat) :
    symbol (middle (input a b c u))=(if nand a b then 53 else 5) := by
  have e : middle (input a b c u)%2^62=middle (input a b c 0)%2^62 := by
    apply advance_congr
    unfold load input
    omega
  have sym : symbol (middle (input a b c u))=symbol (middle (input a b c 0)) := by
    unfold symbol;omega
  rw [sym]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem live1 (a b c : Bool) (u : Nat) : enabled (input a b c u)=true := by
  rw [enabled,first_code];cases nand a b <;> rfl

theorem literal_input (a b c : Bool) (u : Nat) :
    let w := input a b c u
    w.testBit 0=a ∧
    w.testBit 1=b ∧
    w.testBit 28=c := by
  have h := initial a b c u
  dsimp only
  rw [mod_bits h (show 0<84 by decide),
      mod_bits h (show 1<84 by decide),
      mod_bits h (show 28<84 by decide)]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem stored (a b c : Bool) (u : Nat) :
    let w := one a b c u
    w.testBit 0=insert a b ∧
    w.testBit 2=a ∧
    w.testBit 22=c := by
  have h := one_low a b c u
  dsimp only
  rw [mod_bits h (show 0<60 by decide),
      mod_bits h (show 2<60 by decide),
      mod_bits h (show 22<60 by decide)]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem controls (a b c : Bool) (u : Nat) :
    let w := twoWords a b c u
    w.testBit 1=a ∧
    w.testBit 11=gate a b c ∧
    w.testBit 12=(!(b || c)) ∧
    w.testBit 13=(!b) := by
  have h := two_low a b c u
  dsimp only
  rw [mod_bits h (show 1<36 by decide),
      mod_bits h (show 11<36 by decide),
      mod_bits h (show 12<36 by decide),
      mod_bits h (show 13<36 by decide)]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem live2 (a b c : Bool) (u : Nat) (d : Bool) :
    enabled (change d 0 (one a b c u))=true := by
  rw [enabled_low (low 12 (by decide) (mod_change (one_low a b c u) d 0))]
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem update (a b c : Bool) (u : Nat) (d : Bool) :
    (payload (change d 0 (one a b c u))).testBit 11=(gate a b c ^^ d) := by
  have h := truncate (n:=36) (mod_change (one_low a b c u) d 0)
  rw [mod_bits h (show 11<36 by decide)]
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem live3 (a b c : Bool) (u : Nat) (d : Bool) :
    enabled (change d 11 (twoWords a b c u))=true := by
  rw [enabled_low (low 12 (by decide) (mod_change (two_low a b c u) d 11))]
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem live4 (a b c : Bool) (u : Nat) :
    enabled (payload (twoWords a b c u))=(a || !b) := by
  rw [enabled_low (truncate (n:=12) (two_low a b c u))]
  cases a <;> cases b <;> cases c <;> decide +kernel

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Triple
