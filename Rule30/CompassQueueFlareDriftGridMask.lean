import Rule30.CompassQueueFlareDriftMeetCross

/-! The alternating ten-bit pulse still contains its phase seventeen ticks later when the all-tick station reports. An eight-bit prefix suffices. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Center.Reverse (word)

def blocks (b : Bool) : List (List Nat) :=
  if b then
    [[32], [112, 240], [49], [90, 218], [150], [242], [60], [71, 199], [209], [90], [150], [242], [62], [66, 194], [205], [117], [40], [108, 236]]
  else
    [[64], [96, 224], [97], [50, 178], [62, 190], [66, 130, 194], [140, 204], [119, 215], [33, 161], [114, 178, 242], [62], [66, 194], [206], [114], [61], [69, 197], [216], [76]]

def mask (b : Bool) (t : Nat) :=
  ((blocks b).getD t []).foldl (fun a x => a + (2:Nat)^x) 0

set_option maxHeartbeats 16000000 in
theorem checked (b : Bool) : ∀i : Fin 17,
    Valid (Flare.phase i.val) (decide (i.val%2=1)) 8
    (mask b i.val) (mask b (i.val+1)) := by cases b <;> decide +kernel

theorem track (h : Cut.PulseAt x 9 b) (l : t≤17) :
    Band (run x t) (center 9 t) (Flare.phase t) 8 (mask b t) := by
  induction t with
  | zero =>
    rw [run]
    refine ⟨h.1,?_⟩
    rw [show center 9 0=9 by decide,←Port.shrink _ _ 10 8 (by decide),h.2]
    cases b <;> decide
  | succ t ih =>
    have z := (ih (by omega)).next (checked b ⟨t,by omega⟩)
    dsimp only at z
    have a : back (decide (t%2=1))=↑((t+1)/2)-↑(t/2) := by
      unfold back
      split <;> simp_all only [decide_eq_true_eq] <;> omega
    rw [a,show center 9 t-(↑((t+1)/2)-↑(t/2))=center 9 (t+1) by unfold center;omega,
      show Flare.phase t+39-(↑((t+1)/2)-↑(t/2))=Flare.phase (t+1) by unfold Flare.phase;omega] at z
    exact z

theorem visible (h : Cut.PulseAt x 9 b) :
    Base (run x 17) 1 (Flare.phase 17) ∧ run x 17 2=false ∧ run x 17 6=b := by
  have r := track h (t:=17) (by decide)
  have e : ∀b : Bool,∀z : Fin 256,(mask b 17).testBit z.val=true →
      z.val.testBit 1=false ∧ z.val.testBit 5=b := by decide +kernel
  have f := e b ⟨word (run x 17) 1 8,Center.Reverse.short (run x 17) 1 8⟩ r.2
  dsimp only at f
  rw [Center.word_bit _ _ (show 1<8 by decide),Center.word_bit _ _ (show 5<8 by decide)] at f
  exact ⟨r.1,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
