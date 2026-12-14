import Rule30.QuickLibrarySteerRead

/-!
The eastbound reader has a second, longer frame. This file gives arithmetic
for reasoning about its two consecutive passes, including the unbounded
right tail. Bit zero is the leftmost cell of a packed word.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop
open Packet Plan.Packed

def fixed : Nat := 0x10bfc4e70fdffc
def frame (q : Nat) := fixed + 2^54*q
def load (x : Nat) := frame 224 + 2^62*x
def middle (x : Nat) := advance (load x)
def symbol (w : Nat) := w/2^54%256
def reuse (q : Nat) := (q == 5 || q == 53)
def enabled (x : Nat) := reuse (symbol (middle x))
def payload (x : Nat) := advance (middle x) / 2^62

variable {a b n d : Nat}

theorem mod_bits (e : a%2^n=b%2^n) {i : Nat} (lt : i<n) :
    a.testBit i=b.testBit i := by
  have eq := congrArg (fun k => Nat.testBit k i) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] at eq
  exact eq

theorem bits_mod (h : ∀ i<n, a.testBit i=b.testBit i) :
    a%2^n=b%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n <;> simp [Nat.testBit_mod_two_pow, hi, h i]

private theorem update_congr (h : a%2^(n+2)=b%2^(n+2)) :
    update 1 a%2^n=update 1 b%2^n := by
  apply bits_mod
  intro i hi
  simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
  rw [mod_bits h (show i<n+2 by omega),mod_bits h (show 1+i<n+2 by omega),
      mod_bits h (show 2*1+i<n+2 by omega)]

theorem evolve_congr (t : Nat) (h : a%2^(n+2*t)=b%2^(n+2*t)) :
    evolve a t % 2^n=evolve b t % 2^n := by
  induction t generalizing a b with
  | zero => exact h
  | succ t ih =>
    rw [evolve,evolve]
    apply ih
    apply update_congr
    rwa [show n+2*t+2=n+2*(t+1) by omega]

theorem advance_congr (e : a%2^(n+12)=b%2^(n+12)) :
    advance a%2^n=advance b%2^n := by
  apply evolve_congr
  apply bits_mod
  intro i hi
  have same : Plan.Packed.bit 1 (join 1 10 681 a) i 0 =
      Plan.Packed.bit 1 (join 1 10 681 b) i 0 := by
    by_cases small : i<10
    · rw [join_left (by decide) small,join_left (by decide) small]
    rw [join_right (by omega),join_right (by omega)]
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero]
    exact mod_bits e (by omega)
  simpa [Plan.Packed.bit] using same

private theorem shift_evolve (a r t : Nat) : evolve a t >>> r=evolve (a >>> r) t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    have step_eq : update 1 a >>> r=update 1 (a >>> r) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
      congr 3 <;> omega
    rw [evolve,ih,step_eq,evolve]

theorem advance_drop (w k : Nat) : advance w >>> (k+10)=evolve (w >>> k) 11 := by
  rw [advance,shift_evolve]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  simpa [Plan.Packed.bit,show k+10+i-10=k+i by omega] using
    (join_right (L:=1) (x:=0x2a9) (y:=w) (i:=k+10+i) (j:=0) (n:=10) (by omega))

theorem tail_rule (x : Nat) :
    payload x=evolve (frame 224/2^42 + 2^20*x) 22 := by
  have e : load x >>> 42=frame 224/2^42+2^20*x := by
    rw [Nat.shiftRight_eq_div_pow,load]
    omega
  rw [payload,middle,←Nat.shiftRight_eq_div_pow,
    show (62:Nat)=52+10 by decide,advance_drop,
    show (52:Nat)=42+10 by decide,advance_drop,e]
  rfl

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
