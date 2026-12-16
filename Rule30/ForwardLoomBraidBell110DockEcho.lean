import Rule30.ForwardLoomBraidBell110DockBoard
import Rule30.HiddenTileHollyClock

/-! At the longer Holly flight distance used by Bell110 Dock,
the Holly sensor still differs at exactly one sample. -/

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

open Holly.Home (Flight sent sameWest resume arm cold tail start date rail control
  Launched label beat behind)
open Recurrent (frame)
open Holly (operations)

variable {x y v : Row} {i a : Value} {t : Nat} {f : Holly.Map}

theorem beforeFlight (g : Flight x 5785 i f y) (h : Flight v 5785 a f y) (l : t≤965) :
    run x t (-850)=run v t (-850) := by
  by_cases b : t<325
  · exact sameWest g.2.base h.2.base (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 13*25≤t by omega)
  rw [resume,resume v]
  let z := cold (arm 5785 (tail f y))
  exact sameWest (sent (y:=z) g.2).base (sent (y:=z) h.2).base (by omega)

theorem inFlight (g : Launched x 5785 i y) (h : Launched v 5785 a y)
    (l : t≤58606) (d : t≠326) : run x t (-60)=run v t (-60) := by
  by_cases b : rail 5785-2≤ -60-↑t
  · rw [g.free.hears b,h.free.hears b,beat,beat,if_neg (by omega),if_neg (by omega)]
  by_cases p : t≤date 5785
  · have e := g.lower h p (-60-↑t) (by omega)
    rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at e
  rw [show t=date 5785+(t-date 5785) by omega,run_add,run_add v]
  apply light_cone
  intro j _ z
  have e := g.lower h (Nat.le_refl _) (j-↑(date 5785)) (by unfold rail date at *;omega)
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at e

theorem afterFlight (g : Flight x 5785 i f y) (h : Flight v 5785 a f y)
    (l : 59571≤t) (u : t≤69867) : run x t (-850)=run v t (-850) := by
  have e := behind (operations (Holly.Home.control f)) (y:=y) g.read h.read
    (t:=t-59571) (j:= -5635) (by rw [operations.cost];omega) (by rw [operations.cost];decide)
  change run (Fir.view (run x 59571) 4785) (t-59571) (-5635)=
    run (Fir.view (run v 59571) 4785) (t-59571) (-5635) at e
  rwa [Fir.view_run,Fir.view_run,←run_add,←run_add,
    show 59571+(t-59571)=t by omega,Fir.view,Fir.view,show (4785:Int)+(-5635)= -850 by decide] at e

theorem compareFlight (g : Flight x 5785 i f y) (h : Flight v 5785 a f y)
    (l : t≤69867) (d : t≠1291) : run x t (-850)=run v t (-850) := by
  by_cases e : t≤965
  · exact beforeFlight g h e
  by_cases b : t≤59571
  · have z := inFlight g.launching h.launching (t:=t-965) (by omega) (by omega)
    rwa [Holly.Home.start,Holly.Home.start,Fir.view_run,Fir.view_run,←run_add,←run_add,
      show 965+(t-965)=t by omega,Fir.view,Fir.view,show (-790:Int)+(-60)= -850 by decide] at z
  exact afterFlight g h (by omega) l

theorem flightPulse (g : Flight x 5785 i f y) :
    run x 1291 (-850)=decide (i≠4) := by
  have b := g.launching.free.hears (t:=326) (by unfold rail;omega)
  rw [Holly.Home.start,Fir.view_run,←run_add] at b
  exact b.trans ((by decide : ∀u : Value,beat (label u) 326=decide (u≠4)) i)

end Rule30.ForwardLoom.Braid.Bell110Dock
