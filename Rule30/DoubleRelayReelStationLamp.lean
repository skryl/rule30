import Rule30.DoubleRelayReelStationRun

/-!
The Holly Nine marker passes the same column on every visit.
Its phase-zero launch occurs exactly for a high contact at tick 12.
-/
namespace Rule30.DoubleRelay.Reel.Station
open HiddenTile HiddenTile.Holly.Home
open Recurrent (frame)
open Nand (Pair)
open Feed (input update)
set_option Elab.async false

def lamp : Detector := { Nine.detector with start := -4946 }
def sensor : Int := -851
def watch (x : Row) (t : Nat) := ∀ u,u<4096 → run x (t+u) sensor=Nine.beat 0 u

theorem lamp.atView (x : Row) : lamp.fires x ↔ Nine.detector.fires (Fir.view x 18) := by
  simp only [Detector.fires,lamp,Fir.view,show Nine.detector.start= -4964 by rfl,
    show ∀ i : Int,18+(-4964+i)= -4946+i by intro i;omega]

theorem lamp.confirmed {x : Row} {t : Nat} (h : lamp.fires (run x t)) : watch x t := by
  rw [lamp.atView,← Fir.view_run] at h
  intro u l
  have a := Nine.confirmed h u l
  rw [Fir.view_run,Fir.view] at a
  exact a

variable {x y : Row} {p : Pair} {c h : Bool}

theorem Prepared.flying (a : Prepared x y p c h) :
    Nine.Flight false (CyclicScan.Twin.after x 23 (-12)) 1027
      (phase (input p c)) (landing h y) := ⟨by decide,a.send⟩

theorem Prepared.launch (a : Prepared x y p c h) :
    Nine.Launched (Fir.view (run x 910) (-766)) 1027 (phase (input p c))
      (Holly.batch (Nine.landing false) (landing h y)) := by
  have b := a.flying.launching
  rw [Nine.start,CyclicScan.Twin.after,show ForwardLoom.Braid.view=Fir.view by rfl,
    Fir.view_run,← run_add] at b
  have e : Fir.view (Fir.view (run x 910) (-12)) (-754)=Fir.view (run x 910) (-766) := by
    funext i
    rw [Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  rw [show 23+887=910 by rfl,e] at b
  exact b

theorem Prepared.active (a : Prepared x y p c h) :
    phase (input p c)=0 ↔ run x 12 1=true := by
  rw [phaseZero,a.contact]
  cases (update p c).1 <;> decide

theorem Prepared.emitted (a : Prepared x y p c h) (e : run x 12 1=true) :
    lamp.fires (run x 910) := by
  have b := a.launch
  rw [a.active.mpr e] at b
  rw [lamp.atView,Nine.fires]
  intro j l u
  rw [Fir.view,show (18:Int)+(-784+j)= -766+j by omega]
  change Fir.view (run x 910) (-766) j=Nine.signal j
  rw [Nine.signal]
  split
  · rename_i z
    rw [b.2.1 _ z,Nine.arm,if_neg (by unfold Nine.rail;omega)]
  have r := b.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

theorem Prepared.hears (a : Prepared x y p c h) (u : Nat) (l : u≤9752) :
    run x (910+u) sensor=Nine.beat (phase (input p c)) u := by
  have z := a.launch.free.hears (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [Fir.view_run,← run_add,Fir.view] at z
  simpa only [Nine.beat,true_and] using z

theorem Prepared.blank (a : Prepared x y p c h) (u : Fin 10) :
    run x (658+u.val) sensor=false := by
  have b := (Nine.sent (y:=cold (Nine.arm 1027
    (Holly.batch (Nine.landing false) (landing h y)))) a.flying.2).base
  let w := CyclicScan.Twin.after x 23 (-12)
  have z : run (frame w 19) (388+u.val) (-725)=run (fun _ => false) (388+u.val) (-725) := by
    apply light_cone
    intro i l r
    rw [b _ (by omega),cold,if_neg (by omega)]
  have blank (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
  have v := Nine.resumed w (-839) 19 (388+u.val)
  rw [show (-839:Int)+6*↑(19:Nat)= -725 by decide,z,blank] at v
  unfold w CyclicScan.Twin.after at v
  rw [show ForwardLoom.Braid.view=Fir.view by rfl,Fir.view_run,← run_add,Fir.view,
    show 23+(13*19+(388+u.val))=658+u.val by omega] at v
  exact v

end Rule30.DoubleRelay.Reel.Station
