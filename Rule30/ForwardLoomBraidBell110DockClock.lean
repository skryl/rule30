import Rule30.ForwardLoomBraidBell110DockEcho

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

open Holly.Home (Flight sameWest)

def sensor : Int := -878
def flying (x : Row) := view (run x 40) (-28)

variable {x v : Row} {d b : Bool} {t : Nat}

theorem Raw.flight (h : Raw x d) :
    Flight (flying x) 5785 (enter (lap (pick d))) (lift previous) (inward.load (supply latch 0)) := by
  obtain ⟨l,t⟩ := Bell110.act (y:=carry previous (supply latch 0)) h.1.1 h.1.2
  have w : (view x (-9)) 8=d := h.2
  have v : Pulse110.step d Phase.low.data=(lap (pick d)).data := by cases d <;> rfl
  rw [w,v] at t
  have p := into (s:=lap (pick d)) (y:=Holly.Home.issue 5785 (lift previous)
    (inward.load (supply latch 0))) l t
  have e : view (run (Bell110.finish (view x (-9))) 18) (-10)=flying x := by
    funext i
    rw [Bell110.finish,view_run,view_run,view_run,←run_add,view,view,view,flying,view]
    congr 1 <;> omega
  rw [e] at p
  exact ⟨by decide,p⟩

theorem see (x : Row) (t : Nat) :
    run (flying x) t (-850)=run x (40+t) sensor := by
  rw [flying,view_run,←run_add]
  rfl

theorem Raw.pulse (h : Raw x d) : run x 1331 sensor=d := by
  have a := flightPulse h.flight
  rw [see] at a
  exact a.trans (by cases d <;> decide)

theorem Raw.agree (h : Raw x d) (g : Raw v b) (l : t<period) (u : t≠1331) :
    run x t sensor=run v t sensor := by
  by_cases e : t<40
  · apply light_cone
    intro i _ z
    have s : i+9<0 := by unfold sensor at z;omega
    have a := (h.1.1 _ s).trans (g.1.1 _ s).symm
    rwa [view,view,show (-9:Int)+(i+9)=i by omega] at a
  by_cases p : t≤69907
  · have a := compareFlight h.flight g.flight (t:=t-40) (by omega) (by omega)
    rwa [see,see v,Nat.add_sub_of_le (by omega)] at a
  have a := sameWest h.flight.output.base g.flight.output.base
    (t:=t-69907) (j:= -883) (by unfold period at l;omega)
  change run (view (run (flying x) 69867) 33) (t-69907) (-883)=
    run (view (run (flying v) 69867) 33) (t-69907) (-883) at a
  rw [view_run,view_run,←run_add,←run_add,view,view,show (33:Int)+(-883)= -850 by decide,
    see,see v,show 40+(69867+(t-69907))=t by omega] at a
  exact a

def rhythm (t : Nat) := run (board true (fun _ => false)) (t%period) sensor

theorem high (k : Nat) : rhythm (period*k+1331)=true := by
  rw [rhythm,Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide : 1331<period)]
  exact (starts true _).pulse

theorem Raw.trace (h : Raw x d) (t : Nat) :
    run x t sensor=if t%period=1331 then d else rhythm t := by
  have e : period*(t/period)+t%period=t := Nat.div_add_mod _ _
  have z : run x t sensor=run (run x (period*(t/period))) (t%period) sensor := by
    rw [←run_add,e]
  rw [z]
  split
  · rename_i u
    rw [u]
    exact (h.forever _).pulse
  exact (h.forever _).agree (starts true _) (Nat.mod_lt _ (by decide)) (by assumption)

theorem Raw.difference (h : Raw x d) (t : Nat) :
    run x t sensor≠rhythm t ↔ t%period=1331 ∧ d=false := by
  rw [h.trace]
  split
  · rename_i p
    have a : rhythm t=true := by
      have q := high (t/period)
      rw [←p,Nat.div_add_mod] at q
      exact q
    simp [p,a]
  simp [*]

end Rule30.ForwardLoom.Braid.Bell110Dock
