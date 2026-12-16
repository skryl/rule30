import Rule30.MovingReelShortSocket

/-! The last part of the long eastbound flight through landing. -/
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
open Ruler (frame)

def launchRow (x : Row) := view (run x 1103) (-863)
def highRow (x : Row) := frame (launchRow x) 10599
def dropRow (x : Row) := Nine.sample (launchRow x) 1121 585
def lowRow (x : Row) := Nine.port (launchRow x) 1121

variable {x : Row} {i : Retry}

theorem originWord : Has feeder (-2051) 2051 origin := by
  let y := seed (save true) (fun _ => false)
  have h : Receiving (run y 41) (initial (save true).answer) := (seed.starts _ _).operates
  intro j l
  exact ((recorded h.trip).1 j l).trans (h.1 _ (by omega))

theorem low (h : Receiving x i) :
    Has (lowRow x) (-2186) 2186 landing ∧
    ∀r : Nat,r<94 → (seam>>>1581).testBit r=run (lowRow x) r (-989) := by
  have a : LeftEq (lowRow x) (programRow returnOps feeder) := by
    rw [returnPlan];exact h.trip.launch.receive.1
  have b := readback returnSafe settleOK a originWord
  refine ⟨b.1,?_⟩
  intro r u
  exact b.2 r (by omega)

theorem drop (h : Receiving x i) :
    Has (dropRow x) (-2186) 2186 panel ∧
    ∀r : Nat,r<449 → (seam>>>1132).testBit r=run (dropRow x) r (-540) := by
  refine fenced (x:=dropRow x) (j:=-2186) setOK (by decide) (by decide) ?_ (low h).1
  intro r g
  rw [show (-2186:Int)+↑(2186:Nat)=0 by decide,Nat.zero_add]
  exact h.trip.launch.set.pairs g

theorem face (h : Receiving x i) : Has (frame (highRow x) 1122) (-13452) 2769 panel := by
  have a : Has (dropRow x) (-2186+↑(2186:Nat)) 585 Nine.face := by
    intro j l
    rw [show (-2186:Int)+↑(2186:Nat)=0 by decide]
    exact (h.trip.launch.set.2 j l).symm
  have s := ((drop h).1.append a).replace (m:=2769) (b:=panel) (by decide) (by decide +kernel)
  intro j l
  have e := s j l
  rw [highRow,←Ruler.add]
  rw [dropRow,Nine.sample,view,
    show Nine.rail 1121-↑(585:Nat)+(-2186+↑j)= -13452+↑j by unfold Nine.rail;omega] at e
  exact e

theorem high (h : Receiving x i) :
    Has (highRow x) (-13452) 2769 crest ∧
    ∀r : Nat,r<1122 → (seam>>>10).testBit r=run (highRow x) r (-10684) := by
  refine fenced (x:=highRow x) (j:=-13452) flyOK (by decide) (by decide) ?_ (face h)
  intro r g
  rw [highRow,←Ruler.add,show (-13452:Int)+↑(2769:Nat)=Nine.rail 1121-2 by decide]
  exact h.trip.launch.free.pairs _ (by unfold Nine.date;omega)

theorem highAt (x : Row) : highRow x=view (run x 11702) 9736 := by
  funext j
  rw [highRow,frame,launchRow,view_run,view,view,←run_add]
  congr 1 <;> omega

theorem dropAt (x : Row) : dropRow x=view (run x 12824) (-408) := by
  funext j
  rw [dropRow,Nine.sample,view,frame,launchRow,view_run,←run_add,view,view,
    Nine.date,Nine.rail]
  congr 1 <;> omega

theorem lowAt (x : Row) : lowRow x=view (run x 13273) 41 := by
  funext j
  rw [lowRow,Nine.port.actual,view,launchRow,view_run,←run_add,view,view]
  congr 1 <;> omega

end Short
end Retry
end Rule30.MovingReel
