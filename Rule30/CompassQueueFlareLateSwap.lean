import Rule30.CompassQueueFlareLateEntry

/-! A second strip for a single-symbol input. The full Queue
comparison band now changes in just one place between the two
possible generated heads. The same strip rejects the empty word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
open Pulse (Word)
open ForwardLoom
open ForwardLoom.Switch (Tape)
open Watched.Control.Motion.Vault (Ray.walk)
open Fast (Clock Top raw)
open Prefix (alarm)

def live (b : Option Bool) := b.getD false
def high (b : Option Bool) := Ray.walk 0x3b1 (2*launch 0 b.toList)
def fuel (b : Option Bool) := 2^63*high b+0x1c3f7353c1cdcca4

variable (v : Tape) (b : Option Bool)

def seed : Row := fun i =>
  if i<8 then bit (phase 483+(i-8)) else (fuel b).testBit (i-8).toNat

theorem supplied : Source (seed b) 483 (fuel b) := by
  constructor
  · intro i hi
    rw [seed,if_pos hi]
  intro i
  rw [seed,if_neg (by omega),show (8+↑i-8:Int).toNat=i by omega]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem checked : check (finalWord (live b)) 483 (fuel b)=true := by
  cases b with
  | none => decide +kernel
  | some a => cases a <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem changed : check (finalWord false) 385
    (after 483 98 (fuel (some true)) ^^^ 2^161)=true := by decide +kernel

theorem ready : Feed.Ready (seed b) 483 (Feed.state (live b)) :=
  (supplied b).ready _ (checked b)

theorem altered :
    Feed.Ready (Copy.flip (run (seed (some true)) 98) 169) 385 .third := by
  have h := (supplied (some true)).advance (checked (some true)) (by decide : 98≤483)
  exact (h.flip 161).ready false changed

def board := arrange v 483 (seed b)
def edit := Copy.flip (run (board v (some true)) 98) (coord v 169)

theorem firstChange :
    Copy.flip (board v (some false)) (coord v 76)=board v (some true) := by
  have e : Copy.flip (seed (some false)) 76=seed (some true) := by
    funext i
    by_cases l : i<8
    · rw [Copy.flip,if_neg (by omega),seed,seed,if_pos l,if_pos l]
    have a : fuel (some true)=fuel (some false) ^^^ 2^68 := by decide +kernel
    simp only [Copy.flip,seed,if_neg l,a,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  exact Eq.trans (replace v (ready (some false))
    (by decide : 0≤483) 76 (by decide)) (congrArg (arrange v 483) e)

theorem detects :
    alarm.eventually (board v b) ↔
      v.foldl Switch.act (Feed.state (live b))=.first :=
  entry v (by omega) (ready b)

theorem rerouted : alarm.eventually (edit v) ↔ v.foldl Switch.act .third=.first := by
  rw [edit,board,replace v (ready _) (by decide : 98≤483) _ (by decide)]
  exact entry v (by omega) altered

theorem unassisted :
    Flare.first (board [] (some true)) 499 ∧
    (∀ t,¬alarm.fires (run (edit []) t)) ∧
    (∀ t,¬alarm.fires (run (board [] (some false)) t)) ∧
    (∀ t,¬alarm.fires (run (board [] none) t)) :=
  ⟨by
    have h := ready (some true)
    change Flare.first (Toggle.join _ 483) (483+16)
    apply Flare.first.shift _ (Toggle.deliver h.1).2
    rw [(Toggle.deliver h.1).1]
    exact h.2.receive.1 rfl,
    fun t h => (by decide : Switch.State.third≠.first) ((rerouted []).mp ⟨t,h⟩),
    fun t h => (by decide : Switch.State.third≠.first) ((detects [] _).mp ⟨t,h⟩),
    fun t h => (by decide : Switch.State.third≠.first) ((detects [] _).mp ⟨t,h⟩)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
