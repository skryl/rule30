import Rule30.PentaTollSwiftWakeThirdValue

/-!
Check one 23-bit *spatial* marker across all settled columns.
This is proof work. The physical detector itself only tests a
literal word on the current row and one nearby flag.

In each of 23 successive groups of 3,340 bits, one bit per
block and phase records a prefix match. Multiplication by the
geometric sum copies a group into each stage without overlap.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 100000

def width := 2^3340
def scale := (2^76820-1)/(width-1)
def neg : Nat := (width-1)*(2^13360+2^26720+2^33400+2^36740+2^43420+
  2^53440+2^56780+2^60120+2^66800+2^70140)

def want := (4772591 : Nat).testBit
def sense (a m : Nat) := ((m <<< 3340)|||(width-1)) &&& (a*scale ^^^ neg)

def layers : Nat → Nat
  | 0 => 0
  | n+1 => 1+width*layers n

theorem layer (a n : Nat) : a*layers (n+1)=a+width*(a*layers n) := by
  rw [layers,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

theorem bitMod (a i : Nat) (p : i<3340) : (a%width).testBit i=a.testBit i := by
  rw [width,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]

theorem copy {i a : Nat} (p : i<3340) (u : a<width) {h : Nat} (q : h<23) :
    (a*scale).testBit (3340*h+i)=a.testBit i := by
  have step (n h : Nat) (l : h<n) : (a*layers n).testBit (3340*h+i)=a.testBit i := by
    induction n generalizing h with
    | zero => omega
    | succ n ih =>
      rw [layer]
      cases h with
      | zero =>
        rw [Nat.mul_zero,Nat.zero_add,←bitMod _ _ p,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u]
      | succ h =>
        rw [show 3340*(h+1)+i=3340*h+i+3340 by omega,Nat.testBit_add,
          show 2^3340=width by rfl,Nat.add_mul_div_left _ _ (by decide : 0<width),
          Nat.div_eq_of_lt u,Nat.zero_add]
        exact ih _ (by omega)
  rw [show scale=layers 23 by decide +kernel]
  exact step _ _ q

theorem ones {i : Nat} (p : i<3340) : (width-1).testBit i=true := by
  have e : (width-1).testBit i=decide (i<3340) := by
    rw [width,Nat.testBit_two_pow_sub_one]
  exact e.trans (decide_eq_true p)

theorem polarity {i h : Nat} (p : i<3340) (q : h<23) :
    neg.testBit (3340*h+i)=(!want h) := by
  have g : ∀ k : Fin 23,(neg >>> (3340*k.val))%width=
      if want k.val then 0 else width-1 := by decide +kernel
  have d := g ⟨h,q⟩
  change (neg >>> (3340*h))%width=if want h then 0 else width-1 at d
  rw [←Nat.testBit_shiftRight,←bitMod _ _ p,d]
  cases want h <;> simp [ones p]

theorem stage {a i h : Nat} (m : Nat) (p : i<3340) (u : a<width) (q : h<23) :
    (sense a m).testBit (3340*h+i)=true ↔
    (h=0 ∨ m.testBit (3340*(h-1)+i)=true) ∧ a.testBit i=want h := by
  rw [sense,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_xor,
    copy p u q,polarity p q,Bool.and_eq_true]
  apply and_congr
  · cases h with
    | zero => simp [ones p]
    | succ h =>
      have r : (width-1).testBit (3340*(h+1)+i)=false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : width-1<2^3340)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [r,show 3340≤3340*(h+1)+i by omega,
        show 3340*(h+1)+i-3340=3340*h+i by omega]
  cases a.testBit i <;> cases want h <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
