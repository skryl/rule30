import Rule30.CopperFuseTime

/-! One common opportunity for all four inputs. The two strides
are selected by b alone. Their odd factors use the opposite b's elapsed
count, so both cross products are identical. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
def product (n : Nat) := epoch n false*epoch n true
theorem oddProduct (n : Nat) : product n%2=1 := by
  rw [product,Nat.mul_mod,odd,odd]

def scale (n : Nat) := Duo.calibrate (oddProduct n) (1300+count n)
def multiplier (n : Nat) (b : Bool) := (scale n).P*epoch n (!b)
def stride (n : Nat) (b : Bool) := 128*multiplier n b
def travel (n : Nat) (b : Bool) := stride n b*epoch n b

def setup (n : Nat) : Setup :=
  ⟨count n,2^600*(scale n).w,Nat.mul_pos (Nat.two_pow_pos _) (scale n).positive⟩

variable (n : Nat) (b : Bool)

set_option exponentiation.threshold 1024 in
theorem thick : 2^600∣(setup n).w := Nat.dvd_mul_right _ _

theorem oddScale : multiplier n b%2=1 := by
  rw [multiplier,Nat.mul_mod,(scale n).odd,odd]

theorem positive : 0<stride n b := by have := oddScale n b;unfold stride;omega

theorem both : epoch n (!b)*epoch n b=product n := by
  cases b
  · exact Nat.mul_comm _ _
  rfl

set_option exponentiation.threshold 2048 in
theorem sync : 128+travel n b=span (setup n) := by
  have h := (scale n).law
  rw [show 1300+count n+1=rank (count n)+700+600 by unfold rank;omega,
    Nat.pow_add,Nat.pow_add] at h
  change 128+128*((scale n).P*epoch n (!b))*epoch n b=
    128*2^rank (count n)*2^700*(2^600*(scale n).w)
  rw [Nat.mul_assoc,Nat.mul_assoc,both,Nat.add_comm,←Nat.mul_succ,Nat.succ_eq_add_one,h]
  simp only [Nat.mul_assoc]

theorem timing (a : Bool) : 128+stride n b*strobe n a b (count n)=span (setup n) := by
  rw [common];exact sync n b

end Rule30.Copper.Fuse
