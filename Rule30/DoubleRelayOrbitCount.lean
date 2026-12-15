import Rule30.DoubleRelayOrbitVisit

/-!
A finite number of taps gives the low bits of a signed register.
All precisions refer to one orbit. Sample the last active write of
each digit and apply only its fixed geometric polarity.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Ruler

def recent (n i : Nat) := 2^i*(n/2^i)
def counter (q : Bool) (n : Nat) : Int := if q then -1-n else n

theorem recentTime (n i : Nat) : recent n i≤n ∧ n<recent n i+2^i := by
  have := Nat.mod_add_div n (2^i)
  have := Nat.mod_lt n (Nat.two_pow_pos i)
  unfold recent
  omega

namespace Rig
variable (c : Rig)

def actual (n i : Nat) := c.out (recent n i) i
def value (n : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => value n w+2^w*(c.actual n w).toNat
def signed (n w : Nat) : Int :=
  if c.actual n w then ↑(c.value n w)-↑(2^w:Nat) else ↑(c.value n w)

theorem digit (n i : Nat) : c.actual n i=(n.testBit i ^^ c.q) := by
  rw [actual,recent,c.update,Nat.testBit_to_div_mod]

theorem balance (n w : Nat) :
    c.value n w=if c.q then 2^w-1-n%2^w else n%2^w := by
  induction w with
  | zero => cases c.q <;> simp [value] <;> omega
  | succ w ih =>
    rw [value,ih,digit,Nat.mod_pow_succ,←Nat.toNat_testBit]
    have p := Nat.mod_lt n (Nat.two_pow_pos w)
    cases c.q <;> cases n.testBit w <;> simp [Nat.pow_succ] <;> omega

theorem exact (n w : Nat) (fit : n<2^w) : c.signed n w=counter c.q n := by
  rw [signed,c.balance,c.digit,Nat.mod_eq_of_lt fit]
  have z : n.testBit w=false := by
    rw [Nat.testBit_to_div_mod,Nat.div_eq_of_lt fit];rfl
  rw [z,counter]
  cases c.q <;> simp <;> omega

theorem count (n w : Nat) (fit : n+1<2^w) :
    c.signed (n+1) w=c.signed n w+(if c.q then -1 else 1) := by
  rw [c.exact _ _ fit,c.exact _ _ (by omega),counter,counter]
  cases c.q <;> simp <;> omega

/-- The immediate X test signal itself appears at every reached tap.
The two terms after the raw cell are velocity and phase corrections. -/
theorem fromCell (n i : Nat) :
    c.actual n i =
      (frame c.x (c.p*recent n i+c.arrival i+delay (c.side i)) (c.tap i) ^^ c.bias i) := by
  rw [actual,out,A,c.physical,Int.zero_add]

end Rig

theorem sign {a k : Nat} (fa : a<2^k) (n w : Nat) (fit : n<2^w) :
    (install fa).signed n w=(if a=0 then -1-(n:Int) else (n:Int)) := by
  rw [Rig.exact _ _ _ fit]
  simp [install,counter]

theorem launchPhase (a k n t : Nat) (j : Int) :
    frame (frame (launch a k) (cadence k*n)) t j=
      frame (seed a k) (lag k+cadence k*n+t) (j-base k) := by
  have v : launch a k=fun s => frame (seed a k) (lag k) (s-base k) := funext (alignment a k)
  rw [←Ruler.add,v,Nat.add_assoc,Ruler.add (seed a k) (lag k),frame,
    Recurrent.translate,frame]
  congr 1;omega

/-- Absolute observation with no local clock restarts. -/
theorem cell {a k : Nat} (fa : a<2^k) (n i : Nat) :
    let c := install fa
    let t := lag k+cadence k*recent n i+(c.arrival i+delay (c.side i))
    (run (seed a k) t (c.tap i-base k+t) ^^ c.bias i) =
      (n.testBit i ^^ decide (a=0)) := by
  let c := install fa
  have h := (c.fromCell n i).symm.trans (c.digit n i)
  rw [Nat.add_assoc,Ruler.add] at h
  change (frame (frame (launch a k) (cadence k*recent n i))
    (c.arrival i+delay (c.side i)) (c.tap i) ^^ c.bias i)=_ at h
  rw [launchPhase] at h
  exact h

end Rule30.Two.SignedRelay.Restore.Orbit
