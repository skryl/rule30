import Rule30.MovingReelStation
import Rule30.HiddenTileHollyNineDetector

/-! The moving state is tested during its eastbound journey. At the
fixed site -948, the four return values have the same 101-periodic
trace except for a single missing high in the marked case. -/
namespace Rule30.MovingReel
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Fir (view view_run)
open Recurrent (frame)

def lamp : Detector := { Nine.detector with start := -5043 }
def watch (x : Row) (t : Nat) := ∀u,u<4096 → run x (t+u) (-948)=Nine.beat 0 u

theorem lamp.atView (x : Row) : lamp.fires x ↔ Nine.detector.fires (view x (-79)) := by
  simp only [Detector.fires,lamp,view,show Nine.detector.start= -4964 by rfl,
    show ∀i : Int,-79+(-4964+i)= -5043+i by intro i;omega]

theorem lamp.confirmed {x : Row} {t : Nat} (h : lamp.fires (run x t)) : watch x t := by
  rw [lamp.atView,←view_run] at h
  intro u l
  have a := Nine.confirmed h u l
  rw [view_run,view] at a
  exact a

variable {x y : Row} {s : Register} {f : CyclicScan.Twin.Update}

theorem Prepared.flying (h : Prepared x y s f) :
    Nine.Flight false (CyclicScan.Twin.after x 216 (-109)) 1113
      (departure (f s.tally)) (settle.load y) := ⟨by decide,h.send⟩

theorem Prepared.launch (h : Prepared x y s f) :
    Nine.Launched (view (run x 1103) (-863)) 1113 (departure (f s.tally))
      (Holly.batch (Nine.landing false) (settle.load y)) := by
  have a := h.flying.launching
  rw [Nine.start,CyclicScan.Twin.after,show ForwardLoom.Braid.view=view by rfl,view_run,←run_add] at a
  have e : view (view (run x 1103) (-109)) (-754)=view (run x 1103) (-863) := by
    funext i
    rw [view,view,view]
    congr 1
    omega
  rw [show 216+887=1103 by rfl,e] at a
  exact a

theorem Prepared.emitted (h : Prepared x y s f) (e : (s.advance f).a=true) :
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

theorem Prepared.hears (h : Prepared x y s f) (u : Nat) (l : u≤10526) :
    run x (1103+u) (-948)=Nine.beat (departure (f s.tally)) u := by
  have a := h.launch.free.hears (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [view_run,←run_add,view] at a
  simpa only [Nine.beat,true_and] using a

theorem Prepared.blank (h : Prepared x y s f) (u : Fin 10) :
    run x (851+u.val) (-948)=false := by
  have a := (Nine.sent (y:=cold (Nine.arm 1113
    (Holly.batch (Nine.landing false) (settle.load y)))) h.flying.2).base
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

end Rule30.MovingReel
