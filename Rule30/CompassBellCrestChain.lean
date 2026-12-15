import Rule30.CompassBellCrestChainCommand
import Rule30.CompassBellCrestChainSignal

/-!
There is no fixed bound on the first reporting generation over
all these installations. Each pair of inputs differs only in the
second letter. The same detector reads both rows from time zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
open Queue.Flare (first)
open Aligned (code)

theorem fresh (d : Nat) (e : 0<d) :
    (seed d true).length≤command d ∧
    (observed d true (command d)).tape.head?=some true := by
  refine ⟨?_,(actual d).2.2⟩
  have b : 2≤2^d := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤d by omega)
  have g : 1≤2^(d+1)+d-2 := by rw [Nat.pow_succ];omega
  have a := Nat.mul_le_mul_right (d+2) g
  rw [Nat.one_mul] at a
  rw [size,command]
  omega

theorem certified (d : Nat) :
    let p := table d
    let yes := seed d true
    let no := seed d false
    let x := (code p).row yes
    let y := (code p).row no
    Aligned.Fits p ∧ Aligned.First p (p.start yes) d ∧
    First p (CTS.initial p.prog yes) (command d) ∧
    Early.First x 9 (date d) ∧ first x (date d+29) ∧
    (∀ k, (queue d false k).tape.length=2^k*(d+2)) ∧
    ¬Ribbon.trigger.eventually y ∧ ¬Relay.alarm.eventually y := by
  have q := Aligned.both (table d) (aligned d) (seed d false)
  exact ⟨aligned d,hit d,actual d,(signal d).1,(signal d).2,doubling d,silent d,
    fun h => silent d (q.1.mpr (q.2.mp h))⟩

theorem example12 : command 12=114841 ∧ date 12=48345 ∧ date 12+29=48374 := by decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
