import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateCharge

/-!
On zero load an arbitrary constant. On any positive count, clip and decrement. The elapsed time and output cut are independent of the input.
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

open Shield (Frame)
variable {r : Nat}

/-- The mark steers the credit. The time debited from the clock can
    differ from this credit while the following tape is restored. -/
theorem consume {w : Tape → Tape} (p : Trio.Panel (register b) (register d) w m r)
    (hn : 2≤n) (h : Running x n i b) (l : drop x n=w (reserve k s)) (e : i+r=k+j) :
    Running (steps x (12*k)) (n+m) j d ∧ drop (steps x (12*k)) (n+m)=s := by
  have loadAt : drop (steps x (12*i)) n=w (fillTrace (stack i) (reserve k s)) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,l]
    exact p.shift _ _
  obtain ⟨g,z⟩ := p.issue hn h.mark loadAt
  have y : Distance x (n+m) (k+j) := by
    rw [Distance,←e,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel,show trace _ _ _=_ from g,
      show trace _ _ _=_ from p.through h.pulses loadAt,Nat.add_comm i,←append_train]
  refine ⟨⟨y.split.2,?_⟩,?_⟩
  · rw [←steps_add,←Nat.mul_add,←e,Nat.mul_add,steps_add]
    exact z
  rw [Repeat.before,show trace _ _ _=stack k from y.split.1,p.after l,
    reserve,Repeat.packed]

def next (r i : Nat) := if i=0 then r else min i 12-1

def jump (r : Nat) (s : Tape) := device.load (tape (charges r) (reserve (8*r+8) s))

theorem move (hn : 2≤n) (h : Running x n i false) (d : drop x n=jump r s) :
    Running (steps x (402+96*r)) (n+(582+152*r)) (next r i) false ∧
      drop (steps x (402+96*r)) (n+(582+152*r))=s := by
  obtain ⟨a,p⟩ := clamp hn h d
  have e : min i 12+(8*r+7+(r+1)*(decide (i=0)).toNat)=8*r+8+next r i := by
    by_cases u : i=0
    · subst i;simp [next];omega
    simp [next,u];omega
  rw [show 402+96*r=306+12*(8*r+8) by omega,steps_add,
    show n+(582+152*r)=n+450+(152*r+132) by omega]
  exact consume (charge_ok _ r) (by omega) a p e

theorem timed : Frame device.load 450 306 :=
  ((Frame.plain (Flag.tiles device.front)).delay 7).thenDo
    (((Frame.plain (Trio.Logic.fixed device.raw.testBit 162)).inverse device.prelude.reverse).thenDo
      ((Frame.plain (Flag.tiles device.back)).delay 9))

theorem time_jump (r : Nat) : Frame (jump r) (582+152*r) (402+96*r) := by
  have p := timed.thenDo ((Frame.plain (Flag.tiles (charges r))).delay (8*r+8))
  rw [charges_size,show 450+(152*r+132)=582+152*r by omega,
    show 306+(0+12*(8*r+8))=402+96*r by omega] at p
  exact p

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
