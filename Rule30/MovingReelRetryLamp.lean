import Rule30.MovingReelRetryFlight

/-! Only a physically accepted packet produces the alarm word.
The blank interval and launch controls are valid for every retry. -/
namespace Rule30.MovingReel
namespace Retry
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Fir (view view_run)
open Recurrent (frame)

variable {x y : Row} {i : Retry}

theorem Trip.flying (h : Trip x y i) :
    Nine.Flight false (CyclicScan.Twin.after x 216 (-109)) 1121
      (departure (Retry.table i.readout.tally)) (settle.load (Retry.load y)) := ⟨by decide,h.flyingWord⟩

theorem Trip.launch (h : Trip x y i) :
    Nine.Launched (view (run x 1103) (-863)) 1121 (departure (Retry.table i.readout.tally))
      (Holly.batch (Nine.landing false) (settle.load (Retry.load y))) := by
  have a := h.flying.launching
  rw [Nine.start,CyclicScan.Twin.after,show ForwardLoom.Braid.view=view by rfl,view_run,←run_add] at a
  have e : view (view (run x 1103) (-109)) (-754)=view (run x 1103) (-863) := by
    funext i
    rw [view,view,view]
    congr 1
    omega
  rw [show 216+887=1103 by rfl,e] at a
  exact a

theorem Trip.emitted (h : Trip x y i) (e : (i.readout.advance Retry.table).a=true) :
    lamp.fires (run x 1103) := by
  have a := h.launch
  rw [(departure.zero _).mpr e] at a
  rw [lamp.atView,Nine.fires]
  intro j l u
  rw [view,show (-79:Int)+(-784+j)= -863+j by omega]
  change view (run x 1103) (-863) j=Nine.signal j
  rw [Nine.signal]
  split
  · rename_i b
    rw [a.2.1 _ b,Nine.arm,if_neg (by unfold Nine.rail;omega)]
  have r := a.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

theorem Trip.hears (h : Trip x y i) (u : Nat) (l : u≤10598) :
    run x (1103+u) (-948)=Nine.beat (departure (Retry.table i.readout.tally)) u := by
  have a := h.launch.free.hears (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [view_run,←run_add,view] at a
  simpa only [Nine.beat,true_and] using a

theorem Trip.blank (h : Trip x y i) (u : Fin 10) :
    run x (851+u.val) (-948)=false := by
  have a := (Nine.sent (y:=cold (Nine.arm 1121
    (Holly.batch (Nine.landing false) (settle.load (Retry.load y))))) h.flying.2).base
  let w := CyclicScan.Twin.after x 216 (-109)
  have z : run (frame w 19) (388+u.val) (-725)=run (fun _ => false) (388+u.val) (-725) := by
    apply light_cone
    intro i b c
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
  have v := Nine.resumed w (-839) 19 (388+u.val)
  rw [show (-839:Int)+6*↑(19:Nat)= -725 by decide,z,b] at v
  unfold w CyclicScan.Twin.after at v
  rw [show ForwardLoom.Braid.view=view by rfl,view_run,←run_add,view,show 216+(13*19+(388+u.val))=851+u.val by omega] at v
  exact v

end Retry
end Rule30.MovingReel
