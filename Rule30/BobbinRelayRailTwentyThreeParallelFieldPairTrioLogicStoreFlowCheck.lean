import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowProject

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Verify all 16 truth tables on all four input markers at the same footprint.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Project

private theorem part0 (c d x y : Bool) :
    Checked ((false,false),(c,d)) (x,y) := by
  unfold Checked
  cases c <;> cases d <;> cases x <;> cases y <;> decide +kernel

private theorem part1 (c d x y : Bool) :
    Checked ((false,true),(c,d)) (x,y) := by
  unfold Checked
  cases c <;> cases d <;> cases x <;> cases y <;> decide +kernel

private theorem part2 (c d x y : Bool) :
    Checked ((true,false),(c,d)) (x,y) := by
  unfold Checked
  cases c <;> cases d <;> cases x <;> cases y <;> decide +kernel

private theorem part3 (c d x y : Bool) :
    Checked ((true,true),(c,d)) (x,y) := by
  unfold Checked
  cases c <;> cases d <;> cases x <;> cases y <;> decide +kernel

theorem all (r : Bits × Bits) (p : Bits) : Checked r p := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := r
  obtain ⟨x,y⟩ := p
  cases a <;> cases b
  · exact part0 c d x y
  · exact part1 c d x y
  · exact part2 c d x y
  · exact part3 c d x y

def select (f : Function) := assemble (word (code (rows f)))

theorem write (f : Function) (p : Bits) :
    Panel (label p) (Field.register (f p)) (select f) 254 14 := by
  have y := panel (rows f) p (all _ _)
  have e : value (rows f) p=f p := by
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> rfl
  rw [e] at y
  exact y

theorem prefixSize (f : Function) : Prefix (select f) 254 := by
  have h := append (word (code (rows f)))
  rw [(all (rows f) (false,false)).2.1] at h
  exact h

end Project

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
