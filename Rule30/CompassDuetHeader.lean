import Rule30.CompassDuetReturns
import Rule30.Packet

/-!
Two seven-bit payloads. At the common comparison dates the
compiled rows agree on the entire decision suffix except site 3.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Packet (Has evolve)
open Ruler (frame)

def header (b : Bool) : Pulse.Word := [!b,b,b,false,true,true,false]
def device (b : Bool) : Panel := Chime.device (header b)
def seed (b : Bool) : Nat := (355+10*b.toNat)*2^18

theorem spacing (b : Bool) : (device b).P=2048 := by
  change HeadBoundary.power (7+2)*2^4=2048
  decide

theorem stripe (b : Bool) (t i : Nat) :
    (evolve (seed b) t).testBit i=frame (device b).e.seed t (-18+i) := by
  have u : Has (device b).e.seed (-18) (i+1+2*t) (seed b) := by
    intro j _
    change _=HeadSplit.header 7 (Watched.pack (header b)) _
    by_cases v : j<27
    · have x : ∀ b : Bool, ∀ j : Fin 27, (seed b).testBit j.val=
          HeadSplit.header 7 (Watched.pack (header b)) (-18+j.val) := by decide +kernel
      exact x b ⟨j,v⟩
    have e : seed b<2^j := Nat.lt_of_lt_of_le
      (show seed b<2^27 by cases b <;> decide) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow e,HeadSplit.above _ _ _ (by omega)]
  rw [u.after (m:=i+1) t (Nat.le_refl _) i (by omega),frame]
  congr 1;omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
theorem reset (b : Bool) : evolve (seed b) 8192=seed b+1 := by
  cases b <;> decide +kernel

theorem line (b : Bool) : (device b).tap 2= -18 := by
  have m : Rightmost (frame (device b).e.seed 8192) (device b).e.seed (-18) := by
    constructor
    · have a := stripe b 8192 0
      have z := stripe b 0 0
      rw [reset] at a
      rw [Ruler.origin,evolve] at z
      simp only [Int.natCast_zero,Int.add_zero] at a z
      rw [←a,←z,Nat.testBit_zero,Nat.testBit_zero]
      intro e
      have := decide_eq_decide.mp e
      omega
    intro r g
    let i := (r+18).toNat
    have p : 0<i := by unfold i;omega
    have a := stripe b 8192 i
    have z := stripe b 0 i
    rw [reset] at a
    rw [Ruler.origin,evolve] at z
    rw [show r= -18+i by unfold i;omega,←a,←z]
    rw [show i=i-1+1 by omega,Nat.testBit_add_one,Nat.testBit_add_one,
      show (seed b+1)/2=seed b/2 by cases b <;> decide]
  have v := (device b).cell 0 2
  rw [Nat.zero_add,Chime.Panel.fromSeed,Chime.Panel.fromSeed,Nat.mul_zero,Nat.zero_add,
    spacing,Ruler.add] at v
  exact v.unique (Ruler.front m 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem mode (b : Bool) : (device b).mode=b := by
  rw [Panel.mode,Sweep.Panel.lane,Chime.Panel.fromSeed,line,spacing]
  change frame (device b).e.seed 4097 (-18)=b
  exact (stripe b 4097 0).symm.trans (by cases b <;> decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Duet
