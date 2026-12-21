import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffProjection

/-!
A generated threshold and an independent literal physically
control a second independent operand, all at fixed coordinates.
The natural update is a conditional XOR on the unedited orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Rule30.Complexity
open Positive (Pin)
open Cascade (Header)

namespace Duplex
variable {α : Type} {h : Header α} {p : Nat}


def high (h : Header α) (k : Nat) (r : α → Bool) :=
  decide (k≤Flag.score r h.formula h.pins)

theorem signals (a : Tuned h k p) (l : k≤8) (r : α → Bool) (d e : Bool) :
    let v := Rule30.run (board h k p r d e)
    let t := date h k p
    let z := site h k p
    v t z=(!e) ∧ v t (z+1)=(!d) ∧ v t (z+2)=(!high h k r) := by
  let w := device h k p d
  obtain ⟨q,f⟩ := Terminal.passes (checked (!d)) l
  have v : w.valid := q
  have u : w.terminal.width=29 := extent _
  have z := f (w.score r)
  rw [test,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at z
  have topBit : w.bit r=true := by rw [Kit.bit,u];exact z.2
  have t := Kit.target v r e
  rw [topBit,show w.polarity=false from polar a d] at t
  have g1 := Kit.lower (i:=27) (j:=1) v r e (by rw [u]) (by omega)
  have g2 := Kit.lower (i:=26) (j:=2) v r e (by rw [u]) (by omega)
  have y : w.site=site h k p := site_eq _ _ _ _
  have x : w.time=date h k p := clock _ _ _ _
  rw [x,y] at t g1 g2
  exact ⟨t.trans (by cases e <;> rfl),g1.trans z.1.2,g2.trans z.1.1⟩

/-- Conditional XOR under two live controls. The inputs d and e
are separate positive literal sites and the first control is
generated on the same orbit from an unbounded pulse count. -/
theorem gate (a : Tuned h k p) (l : k≤8) (r : α → Bool) (d e : Bool) :
    Rule30.run (board h k p r d e) (date h k p+1) (site h k p+1)=
      (e ^^ (high h k r && d)) := by
  obtain ⟨x,y,z⟩ := signals a l r d e
  rw [Rule30.run,Rule30.step,Rule30.localRule,Int.add_sub_cancel,
    show site h k p+1+1=site h k p+2 by omega,x,y,z]
  cases d <;> cases e <;> cases high h k r <;> rfl

/-- In the separate one-cell diagnostic the enable pin controls
whether changing the raw threshold changes the following write. -/
theorem force (a : Tuned h k p) (l : k≤8) (r : α → Bool) (d e : Bool) :
    let v := Rule30.run (board h k p r d e)
    let t := date h k p
    let z := site h k p
    changed v t (z+2) (!v t (z+2)) (t+1) (z+1)≠v (t+1) (z+1) ↔ d=true := by
  obtain ⟨x,y,z⟩ := signals a l r d e
  dsimp only
  rw [changed,if_neg (by omega),show date h k p+1-date h k p=1 by omega,
    Rule30.run,Rule30.run,Rule30.step,Rule30.localRule,Int.add_sub_cancel,
    show site h k p+1+1=site h k p+2 by omega,setBit,if_neg (by omega),
    setBit,if_neg (by omega),setBit,if_pos rfl,x,y,z,gate a l]
  cases d <;> cases e <;> cases high h k r <;> decide

end Duplex

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
