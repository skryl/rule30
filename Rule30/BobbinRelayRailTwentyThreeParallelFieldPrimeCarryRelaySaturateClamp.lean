import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateParts

/-!
The six-position trigger accepts arbitrary counts, clipping the result at twelve.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

private theorem arm (hn : 2≤n) (h : Mark x n (lead b)) (d : drop x n=device.active s) :
    Running (steps x 222) (n+320) 12 false ∧ drop (steps x 222) (n+320)=s := by
  change drop x n=Rec.concat device.raw.testBit 162
    (Repeat.unscan device.prelude.reverse (tape device.back (reserve 9 s))) at d
  obtain ⟨w,t⟩ := Stage.unpack d
  have u := (parts_ok hn h w (packed b)).future
  rw [←List.reverse_reverse device.prelude] at u
  obtain ⟨p,q⟩ := Live.split u
  rw [At,List.length_reverse,show device.prelude.length=114 by rfl] at p
  rw [List.length_reverse,show device.prelude.length=114 by rfl] at q
  have l : drop (steps x 114) (n+162)=tape device.back (reserve 9 s) := by
    rw [Repeat.before,show trace _ _ _=device.prelude.reverse from p,t,Repeat.packed]
  obtain ⟨a,g⟩ := Live.split q
  rw [At,stack,train_size] at a
  rw [stack,train_size] at g
  obtain ⟨r,c,e⟩ := Weight.Six.carry closing (by omega) (show Distance _ _ 12 from a) ⟨g⟩ l
  rw [←steps_add] at r e
  rw [←steps_add,←steps_add,←Nat.add_assoc] at c
  exact ⟨⟨r,by rw [←steps_add];exact c⟩,e⟩

/-- The unbounded input is accepted. Every count at least twelve leaves
    exactly twelve pulses before the inactive register. -/
theorem clamp (hn : 2≤n) (h : Running x n i false) (d : drop x n=device.load s) :
    Running (steps x 306) (n+450) (min i 12) (decide (i=0)) ∧
    drop (steps x 306) (n+450)=s := by
  by_cases h0 : i<12
  · rw [Nat.min_eq_left (by omega : i≤12)]
    exact Weight.Range.Twelve.trigger.works hn h0 h d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 12≤i)
  rw [Nat.min_eq_right (by omega : 12≤12+k),decide_eq_false (by omega : 12+k≠0)]
  obtain ⟨a,m,t⟩ := Weight.Six.carry opening hn h.pulses h.mark d
  have q : Mark (steps x (12*7)) (n+130) (lead (decide (k≠0))) := by
    cases k with
    | zero =>
      refine ⟨a.future.join ?_⟩
      rw [List.length_reverse,stack,train_size]
      exact m.future
    | succ k =>
      rw [show 12+k.succ=13+k by omega] at a
      exact ⟨a.split.1.future⟩
  have u := arm (by omega) q t
  rw [←steps_add] at u
  exact u

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
