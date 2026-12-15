import Rule30.WatchHeadSentryWait

/-! An independent diagnostic orbit beginning with one edit to the just-written Queue data. The receiver resets and remains eligible, then reaches a permanent silence certificate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def edited := flip (run (board true).x 3136) 3180

def dark (z : Nat) := !active z && answer false 521 (word z 13)
def resumed (x : Nat) := decide (ready x) && inspect 704 dark (x/2^28)
def altered (z : Nat) := count resumed 4 16 (word z 16 ^^^ 2^3179)

set_option Elab.async false in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem checkEdit : inspect 156 altered (fuel true)=true := by
  decide +kernel

theorem afterEdit :
    signalAt (run edited 4) 704 false ∧ ¬Watched.alarm.eventually edited := by
  have p := checkEdit
  rw [inspect_eq] at p
  obtain ⟨z,v,h,u,_⟩ := through (lawful true) p false
  obtain ⟨y,g,d⟩ := last (m:=4) (t:=16) (by decide) h
  have f : edited=build (Watched.Control.ground 16) (word z 16 ^^^ 2^3179) := by
    rw [edited,placed,show 3136=20*156+16 by decide,run_add,u,(stage v _ (by decide)).2,
      show (3180:Int)=1+↑(3179:Nat) by decide,rev]
  rw [resumed,Bool.and_eq_true,decide_eq_true_eq,inspect_eq] at g
  have e : waiting y=installed (y/2^28) := by
    rw [same,pack,←g.1.1,Nat.mod_add_div]
  rw [←f,e] at d
  obtain ⟨w,a,r,j,k⟩ := through g.1.2 g.2 false
  rw [dark,Bool.and_eq_true,Bool.not_eq_true'] at r
  have b : Watched.Control.Gap (installed (y/2^28)) (20*704) (installed w) := ⟨j,k.1⟩
  have c : Watched.Control.Gap (installed w) 13
      (build (Watched.Control.ground 13) (word w 13)) :=
    ⟨(stage a _ (by decide)).2,fun t l => baseline a t (by omega)⟩
  exact ⟨by rw [d.eq];exact ⟨w,a,r.1,j,k⟩,chain ((d.trans b).trans c) (tail r.2)⟩

theorem suppression : run edited 14097 29=false ∧ ¬Watched.alarm.eventually edited := by
  exact ⟨by rw [show 14097=4+(20*704+13) by decide,run_add];exact afterEdit.1.pin,afterEdit.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
