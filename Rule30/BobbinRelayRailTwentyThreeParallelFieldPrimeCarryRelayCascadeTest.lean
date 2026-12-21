import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeAmplify

/-!
The first switch leaves 0 through 5 pulses, the amplifier raises
every positive count to at least 5, and a second switch leaves
exactly 0 or 5. A final switch aligns the duration to 95 periods.
This destructive zero test works on every unscaled count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

theorem clip (hn : 2≤n) (h : Weight.State x n i 4) (d : drop x n=Weight.Six.load s) :
    Weight.State (steps x 184) (n+264) (min i 5) (Flag.code (decide (i=0))) ∧
      drop (steps x 184) (n+264)=s := by
  by_cases e : i<6
  · rw [Nat.min_eq_left (by omega : i≤5)]
    have q : Flag.code (decide (i=0))=Weight.Six.output ⟨i,e⟩ := by
      by_cases z : i=0 <;> simp [Flag.code,Weight.Six.output,z]
    rw [q]
    exact Weight.Six.step (i:=⟨i,e⟩) hn h d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤i)
  rw [Nat.min_eq_right (by omega : 5≤6+k),decide_eq_false (by omega : 6+k≠0)]
  exact Weight.Six.saturated hn h d

def sensor (s : Tape) :=
  Flag.phase (stretch (Weight.Six.load (Flag.phase (Flag.exitTape s))))

theorem binary (hn : 2≤n) (h : Weight.State x n i a)
    (d : drop x n=Flag.phase (stretch (Weight.Six.load s))) :
    Flag.Snapshot (steps x 764) (n+1136) (decide (i=0)) ∧
      drop (steps x 764) (n+1136)=s := by
  obtain ⟨p,q⟩ := Weight.restart hn h d
  obtain ⟨u,v⟩ := clip (by omega) p q
  obtain ⟨w,z⟩ := pass (by omega) u v
  obtain ⟨c,l⟩ := clip (by omega) w z
  rw [show 764=132+184+264+184 by rfl,show n+1136=n+192+264+416+264 by omega,
    steps_add,steps_add,steps_add]
  refine ⟨?_,l⟩
  by_cases e : i=0
  · subst i;exact c
  rw [decide_eq_false e] at c ⊢
  rw [show extra false=4 by rfl,Nat.min_eq_right (by omega : 5≤min i 5+4),
    decide_eq_false (by omega : min i 5+4≠0)] at c
  exact c

theorem test (hn : 2≤n) (h : Weight.State x n i a) (d : drop x n=sensor s) :
    let b := decide (i=0)
    Running (steps x 1140) (n+1682) (Flag.residue b) b ∧ drop (steps x 1140) (n+1682)=s := by
  obtain ⟨r,t⟩ := binary hn h d
  obtain ⟨v,w⟩ := Flag.keep (by omega) r t
  obtain ⟨g,y,z⟩ := Weight.Six.carry (Flag.convert (decide (i=0))) (by omega) v.pulses v.marker w
  rw [show 1140=764+316+12*5 by rfl,steps_add,steps_add,
    show n+1682=n+1136+456+90 by omega]
  exact ⟨⟨g,y⟩,z⟩

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
