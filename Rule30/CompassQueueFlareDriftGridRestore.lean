import Rule30.CompassQueueFlareDriftGridAdd

/-! The new wave recovers both the phase and the full pulse profile. Every later contact can be used again. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Center.Reverse (word)
open Packet (Has)
variable {a : Int} {k : Nat}

theorem Blank.nine (h : Blank x q) :
    Panel 9 (run (Copy.flip x (point q)) 9) (-2+shift q) 49 [392] := by
  have h1 := h.seed.move (d:=false) (r:=[55,311]) (by decide +kernel)
  have h2 := h1.move (d:=false) (r:=[80,336,464]) (by decide +kernel)
  have h3 := h2.move (d:=false) (r:=[89,217,345,473]) (by decide +kernel)
  have h4 := h3.move (d:=true) (r:=[159,415]) (by decide +kernel)
  have h5 := h4.move (d:=true) (r:=[451]) (by decide +kernel)
  have h6 := h5.move (d:=false) (r:=[100]) (by decide +kernel)
  have h7 := h6.move (d:=false) (r:=[190,446]) (by decide +kernel)
  have h8 := h7.move (d:=true) (r:=[263]) (by decide +kernel)
  have h9 := h8.move (d:=false) (r:=[392]) (by decide +kernel)
  simp only [back,Bool.false_eq_true,if_false,if_true,Int.sub_zero] at h9
  rw [show edge q-1-1-1= -2+shift q by unfold edge;omega] at h9
  exact ⟨h9.1.phase (by decide),h9.2⟩

theorem pulled (h : Panel 9 x (a+2) 49 [392]) :
    Cut.PulseAt (run x 26) (a-13) false := by
  apply Cut.travelFrom (b:=true)
  · intro r l
    rw [h.1 _ (by omega)]
    exact same (by omega)
  right
  refine ⟨rfl,?_⟩
  have r := List.mem_singleton.mp h.2
  have v : word x (a+2) 8=136 := by
    rw [←Port.shrink x _ 9 8 (by decide),r]
  rw [show 10=9+1 from rfl,word,show 9=8+1 from rfl,word,
    show a+1+1=a+2 by omega,v,h.1 a (by omega),h.1 (a+1) (by omega),
    show 49+(a-(a+2))=47 by omega,show 49+(a+1-(a+2))=48 by omega]
  decide

theorem Blank.restored (h : Blank x q) :
    Cut.PulseAt (run (Copy.flip x (point q)) 35) (9+shift q-26) false := by
  have z := h.nine
  rw [show -2+shift q= -4+shift q+2 by omega] at z
  have f := pulled z
  rw [←run_add,show -4+shift q-13=9+shift q-26 by omega] at f
  exact f

theorem Blank.again (h : Blank x q) (l : 0<i) (e : i≤q) :
    Cut.PulseAt (slide (run (Copy.flip x (point q)) (858*i-17)) (shift (q-i))) 9 (odd i) := by
  have v := h.restored.flight (33*i-2)
  rw [←run_add,show 35+26*(33*i-2)=858*i-17 by omega,
    show 9+shift q-26-13*↑(33*i-2:Nat)=9+shift (q-i) by unfold shift;omega,
    Bool.false_xor,show (33*i-2)%2=i%2 by omega] at v
  rw [Cut.PulseAt,slideWord]
  refine ⟨?_,v.2⟩
  intro r l
  rw [slide,v.1 _ (by omega)]
  congr 1;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
