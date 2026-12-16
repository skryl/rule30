import Rule30.ForwardLoomBraidBell110SwitchGate

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Holly.Home (Flight issue)
open Bell110 (send receive)

def fixed (y : Row) := receive.load (outward.load (issue 5785 (lift previous) y))
def suffix (o : Cmd) (y : Row) := (op o).load (send.load y)
def tape (o : Cmd) (y : Row) := fixed (suffix o y)
def Contact (x : Row) (s : Phase) :=
  Ready (view x (-9)) (stage s) ∧ allowed s (x (-1))
def Round (x : Row) (o : Cmd) (s : Phase) (y : Row) :=
  LeftEq (view x (-9)) (tape o y) ∧ Contact x s

variable {x y : Row} {s : Phase} {o : Cmd}

theorem encoded (h : Has x 0 (count s) (image s)) : Ready x (stage s) ∧ allowed s (x 8) := by
  cases s with
  | high =>
    refine ⟨?_,⟨fun _ => (h 8 (by decide)).symm.trans (by decide),by intro z;contradiction⟩⟩
    intro i g
    have a : ∀j : Fin 8,(0:Nat).testBit j.val=(256:Nat).testBit j.val := by decide
    exact (a ⟨i,g⟩).trans (h i (by change i<9;omega))
  | rise =>
    refine ⟨?_,⟨by intro z;contradiction,fun _ => (h 8 (by decide)).symm.trans (by decide)⟩⟩
    exact fun i g => h i (by change i<9;omega)
  | middle => exact ⟨h,by simp [allowed]⟩
  | low => exact ⟨h,by simp [allowed]⟩

theorem Round.flight (g : Round x o s y) :
    Flight (flying x) 5785 (enter (lap s)) (lift previous) (suffix o y) := by
  obtain ⟨l,t⟩ := Bell110.act (y:=outward.load (issue 5785 (lift previous) (suffix o y)))
    g.1 g.2.1
  have a : allowed s (view x (-9) 8) := g.2.2
  rw [Bell110.route a] at t
  have p := into (s:=lap s) (y:=issue 5785 (lift previous) (suffix o y)) l t
  have e : view (run (Bell110.finish (view x (-9))) 18) (-10)=flying x := by
    funext i
    rw [Bell110.finish,view_run,view_run,view_run,←run_add,view,view,view,flying,view]
    congr 1 <;> omega
  rw [e] at p
  exact ⟨by decide,p⟩

theorem Round.landed (g : Round x o s y) :
    Holly.Packet (view (run x 69907) 5) (suffix o y) (exitPort s) := by
  have a := g.flight.output
  rw [lifted,correct] at a
  change Holly.Packet (view (run (flying x) 69867) 33) (suffix o y) (exitPort s) at a
  have e : view (run (flying x) 69867) 33=view (run x 69907) 5 := by
    funext j
    rw [flying,view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at a

theorem Round.offer (g : Round x o s y) :
    LeftEq (run x 69919) (send.load y) ∧ Has (run x 69919) 0 8 (Switch.offer o s) := by
  obtain ⟨cmd,h⟩ := readied (safe o) (y:=send.load y) g.landed.base
  have e : (op o).turn (view (run x 69907) 5)=run x 69919 := by
    funext i
    have a : (op o).ticks=12 := by cases o <;> rfl
    have b : (op o).width=17 := by cases o <;> rfl
    rw [Routing.Op.turn,a,b,view_run,←run_add,view]
    congr 1 <;> omega
  rw [←e]
  exact ⟨h,Relay.act (k:=6) cmd g.landed.word (by cases o <;> cases s <;> decide) (input o s)⟩

theorem Round.next (g : Round x o s y) :
    LeftEq (view (run x period) (-9)) y ∧ Contact (run x period) (move o s) := by
  obtain ⟨p,a⟩ := g.offer
  obtain ⟨cmd,b⟩ := readied Bell110.safeSend p
  have z := encoded (s:=move o s)
    (Relay.act (m:=count (move o s)) (k:=9) cmd a (by cases o <;> cases s <;> decide) (sent o s))
  have e : send.turn (run x 69919)=view (run x period) (-9) := by
    funext i
    change run (run x 69919) 17 (i+17-26)=run x 69936 (-9+i)
    rw [←run_add]
    congr 1 <;> omega
  rw [e] at b z
  exact ⟨b,z⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
