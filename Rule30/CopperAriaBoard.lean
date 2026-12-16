import Rule30.CopperAriaShift

/-! Shift the initialization of the installed ruler only. The reader receives the original program and original tape age. Rank zero remains aligned while the rank-one reference is inverted. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Refrain (pin slack instant Step accepts)

def shadow (d : Nat) (u : Word) := Quartet.synthetic (age 0 u+d)
def carrier (q : Socket) (d : Nat) (u : Word) : Clock :=
  {Chant.reader q (shadow d u) with E:=age 0 u}
def install (q : Socket) (d : Nat) (u : Word) := Chant.board q (shadow d u)

variable (q : Socket) (d : Nat) (u : Word)

theorem shifted (a : d%8=4) : age 0 (shadow d u)=age 0 u+d := by
  apply Quartet.decodedAge <;> rw [age,Nat.pow_zero,Nat.one_mul] <;> omega

theorem loaded : Queue.Binary.Loaded (carrier q d u) q.prog := Chant.loaded q (shadow d u)

theorem rank {i : Nat} (h : i≤q.command) :
    (carrier q d u).tap (i+1)=q.clock.tap (i+1) := Chant.tap q (shadow d u) h

theorem reference {i : Nat} (h : i≤q.command) (t : Nat) :
    (carrier q d u).row t ((carrier q d u).tap (i+1))=
      q.clock.row (q.entry (shadow d u)+t) (q.clock.tap (i+1)) := by
  rw [rank _ _ _ h,q.clock.add]
  have e : ∀j≥q.ray,Chant.seed q (shadow d u) j=(q.clock.row (q.entry (shadow d u))) j :=
    Chant.rail q (shadow d u)
  exact Ruler.same e _ _ (Coupler.Copy.ordered q h)

theorem angle {i : Nat} (h : i≤q.command) (a : d%8=4) :
    pin (carrier q d u) i=q.clock.row (q.bias+2^i+d) (q.clock.tap (i+1)) := by
  let c := carrier q d u
  have l := c.offset_age (2^i) (i+2)
  change age 0 u+c.offset (2^i) (i+2)=2^i+2^(i+2)*(age 0 u+1) at l
  rw [Nat.pow_succ _ (i+1),Nat.mul_assoc] at l
  have z : q.entry (shadow d u)+c.offset (2^i) (i+2)=
      q.bias+2^i+d+2^(i+1)*(2*(age 0 u+1)) := by
    rw [Socket.entry,shifted d u a]
    omega
  rw [pin,reference _ _ _ h,z,q.clock.stride,decide_eq_false (by omega),Bool.xor_false]

theorem aligned (a : d%8=4) : pin (carrier q d u) 0=true := by
  have z : d=2*(2*(1+2*(d/8))) := by omega
  rw [angle _ _ _ (Nat.zero_le _) a,z]
  have e := q.clock.stride (q.bias+2^0) 1 (2*(1+2*(d/8)))
  rw [decide_eq_false (by omega),Bool.xor_false,Socket.bias,GuardBank.adjusted _ _ _ (by omega)] at e
  exact e

theorem inverted (a : d%8=4) (g : 1≤q.command) : pin (carrier q d u) 1=false := by
  have z : d=4*(2*(d/8)+1) := by omega
  rw [angle _ _ _ g a,z]
  have e := q.clock.stride (q.bias+2^1) 2 (2*(d/8)+1)
  rw [decide_eq_true (by omega),Socket.bias,GuardBank.adjusted _ _ _ (by omega)] at e
  exact e

end Rule30.Copper.Aria
