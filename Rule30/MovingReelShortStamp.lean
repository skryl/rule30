import Rule30.MovingReelShortTiming

/-! Fourteen adjacent cells suffice to force all eleven samples. -/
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

open Plan.Packed (pack pack_bit pack_lt join)
open HiddenTile.Fir (view view_run)

def glyph := stamp%2^14
def token : Detector where
  start := -958
  pattern := List.ofFn fun i : Fin 14 => glyph.testBit i.val
  nonempty := by intro h;have z := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at z;omega

theorem holds (x : Row) : token.fires x ↔ Has x (-958) 14 glyph := by
  simp only [Detector.fires,token,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l
    exact (h ⟨i,l⟩).symm
  exact fun h j => (h j.val j.isLt).symm

set_option maxHeartbeats 4000000 in
theorem test : ∀q : Fin 128,∀j : Fin 11,
    (evolve (join 1 14 glyph q.val) j.val).testBit (10-j.val)=key.testBit j.val :=
  by decide +kernel

theorem sound {x : Row} {t : Nat} (h : token.fires (run x t)) : hit x t := by
  let q : Fin 128 := ⟨pack (fun i => run x t (-958+↑(14:Nat)+↑i)) 7,pack_lt _ _⟩
  have a : Has (run x t) (-958+↑(14:Nat)) 7 q.val := by
    intro i l
    simp [q,pack_bit,l]
  intro j
  have z := (((holds _).mp h).append a).after j.val (m:=10-j.val+1) (by omega)
    (10-j.val) (by omega)
  rw [test q j,←run_add,show -958+↑j.val+↑(10-j.val:Nat)=(-948:Int) by omega] at z
  exact z.symm

def route := Stride.parse
  "33333333333333333333333333333333333333333333333333333333333333333313333333333333333333333333333311"

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
theorem piece : Stride.elapsed route=288 ∧
    Stride.checkSteps (evolve (Nine.packed 0) 288) 904 1448 (Nine.packed 0) route=true ∧
    agree 14 (evolve (evolve (Nine.packed 0) 288) 194>>>471) glyph=true := by decide +kernel

theorem shown {x : Row} (h : Nine.Trigger x 0) : Has (run x 482) (-95) 14 glyph := by
  have z := Stride.sound h.raw piece.2.1
  rw [piece.1] at z
  have a := z.after (m:=485) 194 (by decide)
  have p : Has (run x 482) (-95) 14 (evolve (evolve (Nine.packed 0) 288) 194>>>471) := by
    intro j l
    rw [Nat.testBit_shiftRight]
    have b := a (471+j) (by omega)
    rw [←run_add,show -1048+↑(288:Nat)+↑(194:Nat)+↑(471+j:Nat)= -95+(j:Int) by omega] at b
    exact b
  exact p.replace (by decide) piece.2.2

theorem emitted {x : Row} {i : Retry} (h : Receiving x i) (e : i=.ready) :
    token.fires (run x (1103+482)) := by
  have a := h.trip.launch
  rw [(departure.zero _).mpr ((Retry.active _).mpr e)] at a
  obtain ⟨_,y,g,u⟩ := a.free
  have b := shown g
  rw [holds,run_add]
  intro j l
  have p : run y 482 (-95+↑j)=run (view (run x 1103) (-863)) 482 (-95+↑j) := by
    apply light_cone
    intro k r _
    exact (u k (by unfold Nine.rail;omega)).symm
  rw [b j l,p,view_run,view,show -863+(-95+↑j)= -958+(j:Int) by omega]

end Short
end Retry
end Rule30.MovingReel
