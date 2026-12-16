import Rule30.MovingReelShortTransit

/-! Three contiguous records at a single fixed sensor. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

open HiddenTile.Fir (view view_run)
variable {x : Row} {i : Retry} {s : Register} {v : Bool}

theorem regular (h : Receiving x i) (t : Nat) (l : 10589≤t) (u : t≤10598) :
    run x (1103+t) (-948)=(seam.testBit (t-10589)) := by
  have e (j : Holly.Phase) : ∀r : Fin 10,
      Nine.beat j (10589+r.val)=seam.testBit r.val := by
    clear h;decide +revert +kernel
  rw [h.trip.hears t u]
  have a := e (departure (Retry.table i.readout.tally)) ⟨t-10589,by omega⟩
  dsimp only at a
  rwa [show 10589+(t-10589)=t by omega] at a

theorem initial (j : Holly.Phase) (r : Nat) (u : r<10) :
    Nine.beat j r=seam.testBit (2778+r) := by
  have e : ∀k : Holly.Phase, ∀s : Fin 10,
      Nine.beat k s.val=seam.testBit (2778+s.val) := by decide +kernel
  exact e j ⟨r,u⟩

theorem listen (h : Receiving x i) (t : Nat) (u : t<2788) :
    seam.testBit t=run x (11692+t) (-948) := by
  by_cases l : t<10
  · rw [show 11692+t=1103+(10589+t) by omega,regular h _ (by omega) (by omega),
      Nat.add_sub_cancel_left]
  by_cases a : t<1132
  · have z := (high h).2 (t-10) (by omega)
    rw [Nat.testBit_shiftRight,highAt,view_run,view,←run_add,Nat.add_sub_of_le (by omega),
      show 11702+(t-10)=11692+t by omega] at z
    exact z
  by_cases b : t<1581
  · have z := (drop h).2 (t-1132) (by omega)
    rw [Nat.testBit_shiftRight,dropAt,view_run,view,←run_add,Nat.add_sub_of_le (by omega),
      show 12824+(t-1132)=11692+t by omega] at z
    exact z
  by_cases c : t<1675
  · have z := (low h).2 (t-1581) (by omega)
    rw [Nat.testBit_shiftRight,lowAt,view_run,view,←run_add,Nat.add_sub_of_le (by omega),
      show 13273+(t-1581)=11692+t by omega] at z
    exact z
  have w := h.trip.returns
  have p : Receiving (run x speed) i.next := w
  by_cases d : t<2778
  · have z := (recorded p.trip).2 (t-1675) (by omega)
    rw [Nat.testBit_shiftRight,←run_add,Nat.add_sub_of_le (by omega),
      show speed+(t-1675)=11692+t by unfold speed;omega] at z
    exact z
  rw [show 11692+t=speed+(1103+(t-2778)) by unfold speed;omega,
    run_add,p.trip.hears _ (by omega),initial _ _ (by omega),Nat.add_sub_of_le (by omega)]

theorem afterReceipt (h : Receiving x i) (t : Nat) (u : t<1113) :
    seam.testBit (1675+t)=run x t (-948) := by
  by_cases b : t<1103
  · have z := (recorded h.trip).2 t b
    rwa [Nat.testBit_shiftRight] at z
  rw [show t=1103+(t-1103) by omega,h.trip.hears _ (by omega),initial _ _ (by omega),
    show 1675+(1103+(t-1103))=2778+(t-1103) by omega]

theorem here (h : Born x s) (t : Nat) (u : t<1154) :
    start.testBit t=run x t (-948) := by
  by_cases b : t<41
  · have a : LeftEq (view x 21) (programRow initOps feeder) := Producing.west h
    have z := (readback initSafe firstOK a originWord).2 t (by omega)
    rw [view_run,view] at z
    exact z
  have l : agree 1113 (start>>>41) (seam>>>1675)=true := by decide +kernel
  have g := congrArg (fun n : Nat => n.testBit (t-41)) (beq_iff_eq.mp l)
  simp [Nat.testBit_and,show t-41<1113 by omega,Nat.testBit_shiftRight] at g
  have z := afterReceipt (show Receiving (run x 41) (Retry.initial s.answer) from h.operates)
    (t-41) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at z
  rw [Nat.add_sub_of_le (by omega : 41≤t)] at g
  exact g.trans z

theorem coming (h : Courier x 102 v) (t : Nat) (u : t<2150) :
    early.testBit t=run x t (-948) := by
  by_cases b : t<1037
  · have a : LeftEq (view x (dest 102)) (programRow travelOps feeder) := by
      rw [travelOps,approach];exact h.1
    have z := (readback travelSafe journeyOK a originWord).2 t (by omega)
    rw [view_run,view] at z
    exact z
  have a : Sender (run x 1020) (Retry.initial v) := by
    have z := h.arrive
    rw [decide_eq_false (by decide : ¬102%2=1),Bool.xor_false] at z
    exact z
  have w := a.consume
  rw [←run_add,show 1020+17=1037 by decide] at w
  have l : agree 1113 (early>>>1037) (seam>>>1675)=true := by decide +kernel
  have g := congrArg (fun n : Nat => n.testBit (t-1037)) (beq_iff_eq.mp l)
  simp [Nat.testBit_and,show t-1037<1113 by omega,Nat.testBit_shiftRight] at g
  have z := afterReceipt w (t-1037) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at z
  rw [Nat.add_sub_of_le (by omega : 1037≤t)] at g
  exact g.trans z

end Short
end Retry
end Rule30.MovingReel
