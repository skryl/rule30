import Rule30.ForwardLoomBraidBell110DockPlan
import Rule30.ForwardLoomBraidBell110DockVerify

/-! Verify the reference trace through the landing, return
and next launch, with twelve additional ticks on either side. -/

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

def launch (x : Row) := Home.start (flying x)
def crest (x : Row) := Ruler.frame (launch x) 52415
def dropRow (x : Row) := Home.sample (launch x) 5785
def readyRow (x : Row) := Home.port (launch x) 5785

variable {x : Row} {d : Bool}

theorem carried (h : Raw x d) : LeftEq (readyRow x) returnTape :=
  h.flight.launching.receive.1

theorem returnCheck (h : Raw x d) :
    Has (readyRow x) (-17098) 17098 landing ∧
    ∀i : Nat,i<11421 → (samples>>>6112).testBit i=run (readyRow x) i (-5677) :=
  checked safe commandsOK ((carried h).trans installed) endWord

theorem below (h : Raw x d) :
    Has (dropRow x) (-17098) 17098 panel ∧
    ∀i : Nat,i<314 → (samples>>>5798).testBit i=run (dropRow x) i (-5363) := by
  refine fenced (x:=dropRow x) (j:= -17098) bottomOK (by decide) (by decide) ?_ (returnCheck h).1
  intro r g
  rw [Nat.zero_add]
  exact h.flight.launching.set.pairs g

theorem filled (h : Raw x d) : Has (Ruler.frame (crest x) 5786) (-69996) 17522 panel := by
  have f : Has (dropRow x) (-17098+↑(17098:Nat)) 424 Home.face := by
    intro k l
    exact (h.flight.launching.set.2 k (by omega)).symm
  have z := (below h).1.append f
  have p := z.replace (m:=17522) (b:=panel) (by decide) (by decide +kernel)
  intro i l
  have e := p i l
  rw [crest,←Ruler.add]
  rw [dropRow,Home.sample,Fir.view,show Home.rail 5785-426+(-17098+↑i)= -69996+↑i by
    unfold Home.rail
    omega] at e
  exact e

theorem above (h : Raw x d) :
    Has (crest x) (-69996) 17522 west ∧
    ∀i : Nat,i<5786 → (samples>>>12).testBit i=run (crest x) i (-52475) := by
  refine fenced (x:=crest x) (j:= -69996) topOK (by decide) (by decide) ?_ (filled h)
  intro r g
  rw [crest,←Ruler.add]
  exact h.flight.launching.free.pairs (t:=52415+r) (by unfold Home.date;omega)

theorem launched (x : Row) : launch x=view (run x 1005) (-818) := by
  funext j
  change view (run (flying x) 965) (-790) j=_
  rw [flying,view_run,←run_add,view,view,view]
  congr 1 <;> omega

theorem atCrest (x : Row) : crest x=view (run x 53420) 51597 := by
  funext j
  rw [crest,Ruler.frame,launched,view_run,←run_add,view,view]
  congr 1 <;> omega

theorem atDrop (x : Row) : dropRow x=view (run x 59206) 4485 := by
  funext j
  rw [dropRow,Home.sample,Fir.view,Ruler.frame,launched,view_run,←run_add,view,view,
    Home.date,Home.rail]
  congr 1 <;> omega

theorem atReady (x : Row) : readyRow x=view (run x 59520) 4799 := by
  funext j
  rw [readyRow,Home.port.actual,Fir.view,launched,view_run,←run_add,view,view]
  congr 1 <;> omega

theorem interior (h : Raw x d) (i : Nat) (l : 12≤i) (u : i<17533) :
    samples.testBit i=run x (53408+i) sensor := by
  by_cases b : i<5798
  · have z := (above h).2 (i-12) (by omega)
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le l,atCrest,view_run,←run_add,view,
      show 53420+(i-12)=53408+i by omega] at z
    exact z
  by_cases c : i<6112
  · have z := (below h).2 (i-5798) (by omega)
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega),atDrop,view_run,←run_add,view,
      show 59206+(i-5798)=53408+i by omega] at z
    exact z
  have z := (returnCheck h).2 (i-6112) (by omega)
  rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega),atReady,view_run,←run_add,view,
    show 59520+(i-6112)=53408+i by omega] at z
  exact z

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
