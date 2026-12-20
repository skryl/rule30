import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalStock

/-!
The west stock on both sides of the launch has a 48-tick period.
The 444-tick launch is a change of phase of the same clock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Crystal.Watch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

theorem block : Steady pulse48.reverse pulse48.reverse stockWord 656 := by
  apply steady <;> decide +kernel

private theorem passive (s : Tape) :
    Repeat.unscan pulse48.reverse (Rec.concat stockWord.testBit 656 s)=
    Rec.concat stockWord.testBit 656 (Repeat.unscan pulse48.reverse s) := by
  rw [Race.Guard.Stable.unpack block.1]
  have equal : ∀i<656,stockWord.testBit i=fillTrace pulse48.reverse stockWord.testBit i :=
    fun i hi => (block.2 ⟨i,hi⟩).symm
  funext i
  rw [Rec.concat,Rec.concat]
  split
  · have g := Zero.Cycle.undo equal pulse48.reverse i (by assumption)
    rw [Repeat.unpacked] at g
    exact g
  rfl

theorem invariant : Repeat.unscan pulse48.reverse stock=stock := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [copy,passive,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem stable : fillTrace pulse48.reverse stock=stock := by
  have h := Repeat.packed pulse48.reverse stock
  rw [invariant] at h
  exact h

theorem preclock : fillTrace layer.reverse (Repeat.unscan lead.reverse stock)=
    Repeat.unscan lead.reverse stock := by
  have e : lead.reverse ++ layer.reverse=pulse48.reverse ++ lead.reverse := by decide +kernel
  have d : ∀ s : Tape,fillTrace lead.reverse s=stock → s=Repeat.unscan lead.reverse stock := by
    intro s f
    rw [←f,Repeat.unpacked]
  apply d
  rw [←fill_append,e,fill_append,Repeat.packed,stable]

theorem preloaded {x : Tape} {n : Nat} (h : drop x n=load stock) :
    drop x (n+717)=Repeat.unscan lead.reverse stock :=
  (Stage.unpack (l:=717) h).2

end Field.Crystal.Watch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
