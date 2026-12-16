import Rule30.PentaTollEastStrikeGridMemoryPath
import Rule30.PentaTollEastStrikeGridWindow

/-! Two launches in their original time windows, followed by a return
to packet 0 or 1 at the original position. The launch phases retain the
four possibilities for the stored bit and the current pickup. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Memory
open HiddenTile
open ForwardLoom.B75
open HiddenTile.Fir (view)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Filter (Mask accepts)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def path (c : Command) (y : Row) := Filter.primary (leader c)
  (Strike.pack (firstOps c) (marker (Strike.pack (late (table c)) y)))

abbrev Launch (x y : Row) (i : Holly.Phase) :=
  Strike.Takes (run x 19) y i 36 72 7 (spins 34)

variable {x y : Row} {j : Holly.Phase} {i : StrikePort.Digit} {b : Bool}
variable {c : Command} {n : Nat}

theorem pathPins (c : Command) (h : Pins x n y) :
    Pins (path c x) (439462+n) (path c y) := by
  have a := Filter.primaryPins (leader c)
    (packPins (firstOps c) (markerPins (packPins (late (table c)) h)))
  obtain ⟨d,e⟩ := duration c
  rw [d,e,show 14915+(98296+(14915+(311336+n)))=439462+n by omega] at a
  exact a

theorem second (h : Holly.Held x (marker y) j) : Launch x y (Meter.rotated 7 j) := by
  have r := Holly.Held.step (a:=spins 7) (y:=target y) h
  rw [spinCost,spinApply] at r
  have q : Recurrent.frame x 7=Strike.dock (run x 19) 72 7 := by
    funext k
    rw [Recurrent.frame,Strike.dock,view,←run_add]
    congr 1 <;> omega
  rw [q] at r
  exact ⟨by decide,r⟩

theorem train (h : Launch x (Strike.pack cs y) j) :
    Strike.Region (run x 19) (14896+Strike.elapsed cs) (j=0) ∧
    Holly.Held (run x (14915+Strike.elapsed cs)) y (Strike.execute cs (start j)) := by
  have r : Strike.Region (run x 19) 14896 (j=0) :=
    h.region (by decide) (by decide) (by decide) (fun _ => rfl) (by simp) (by decide)
  have p : Holly.Held (run (run x 19) 14896) (Strike.pack cs y) (start j) := by
    have f := h.read (by rw [spinCost])
    rw [spinApply] at f
    exact f
  have a := Strike.extend (y:=y) cs r p
  rw [←run_add,←Nat.add_assoc] at a
  exact a

theorem route (h : Held x (path c y) (StrikePort.state i)) :
    run x 19 (-8)=emit c i ∧ Window x (emit c i) ∧
    Holly.Held (run x 439462) y (last (accepts c.2 i)) := by
  let z := Strike.pack (late (table c)) y
  have f : Filter.Loaded x (target (Strike.pack (firstOps c) (marker z))) (leader c) i := h
  have g : Launch x (Strike.pack (firstOps c) (marker z)) (Filter.phase (leader c) i) :=
    ⟨by decide,f.launch⟩
  obtain ⟨p,u,v,w,r⟩ := layout c i
  obtain ⟨d,e⟩ := duration c
  have a := train (cs:=firstOps c) (y:=marker z) g
  rw [d,w,u] at a
  have b := train (cs:=late (table c)) (y:=y) (second (y:=z) a.2)
  rw [e,update,←run_add,←run_add] at b
  rw [r] at b
  refine ⟨f.pulse.trans p,⟨a.1,decide (Meter.rotated 7 (middle (index c i))=0),?_,?_⟩,b.2⟩
  · exact fun t => decide_eq_true (v t)
  simpa only [decide_eq_true_eq] using b.1

def stored (b : Bool) : Two.Feedback.Five.State := if b then 1 else 0

theorem returns (h : Holly.Held x (finish y) (last b)) :
    Held (run x 15289) y (stored b) := by
  have v : Holly.Home.Nine.Flight false x 1274 (last b)
      (Holly.load (spins 5) (Toll.entry (skewed 7 y))) := ⟨by decide,h⟩
  have r := Holly.Held.step (a:=spins 5) (y:=Toll.entry (skewed 7 y)) v.read
  rw [spinCost,spinApply,show Meter.rotated 5 (Holly.Home.Nine.landedPhase false (last b))=
      Holly.entry (Toll.landing (stored b)) by cases b <;> decide,Toll.frame,
    show (Holly.Home.Nine.landing false).length=5 by rfl] at r
  have p := restored (n:=7) (y:=y) (ingress (a:=stored b) (y:=skewed 7 y) r)
  rw [←drift,more,more,more] at p
  rw [show (↑(1274:Nat):Int)-971-6*↑(5:Nat)+(-6*↑(5:Nat)+(-12+ -33*↑(7:Nat)))=0 by omega,
    origin,show 1847+10*1274+13*5+(13*5+(26+78*7))=15289 by decide] at p
  exact p

end Rule30.Penta.Toll.East.StrikeGrid.Memory
