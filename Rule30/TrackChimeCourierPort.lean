import Rule30.TrackChimeCourierLine
import Rule30.TrackChimePin

/-! A remote launch and its receipt. The launch site can be any
distance east of the receiver, and the start may be arbitrarily late.
This is a sufficient port condition, not a source for the port. -/
namespace Rule30.TrackChime.Courier
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 1200000

def date (m : Nat) := 1048576*m+12572
def source (x : Row) (t k : Nat) := view (run x t) (160+↑k)
def receive (x : Row) (t : Nat) := view (run x t) 160

variable {x y : Row} {t k m : Nat} {b : Bool}

theorem moved (x : Row) (t k : Nat) :
    trip 391 (source x t k) k=receive x (t+73400320*k) := by
  funext j
  rw [trip,source,HiddenTile.Fir.view_run,←run_add,receive,view,view,view,slow]
  congr 1;omega

theorem pass (g : Port (source x t k) (control 391) b) :
    Port (receive x (t+73400320*k)) (control 391) b := by
  rw [←moved]
  exact travel g _

theorem restored (g : Port (source x t k) (prepare 391 k y) b) :
    Port (receive x (t+73400320*k)) y b := by
  rw [←moved]
  exact ship g

theorem bit (g : Port (source x t k) (control 391) b) :
    run x (t+73400320*k) 164=run x t (164+↑k) := by
  have z := (window (pass g)).2.2.2.2
  have a := (window g).2.2.2.2
  rw [source,view,show 160+(k:Int)+4=164+↑k by omega] at a
  exact z.trans a.symm

theorem sampled (x : Row) (m : Nat) :
    receive x (date m)=Gate.port (run x (1048576*m)) := by
  rw [receive,date,run_add,Gate.port]

theorem samePhase (m k : Nat) :
    date (m+70*k)=date m+73400320*k ∧
    (1048576*(m+70*k))%35=1048576*m%35 ∧ (m+70*k)%2=m%2 := by
  unfold date
  omega

theorem delivered (g : Port (source x (date m) k) (control 391) b) :
    Gate.asked x (m+70*k) ∧ Gate.sample (run x (1048576*(m+70*k)))=b := by
  have h := pass g
  rw [←(samePhase m k).1] at h
  have a := (window h).1
  rw [receive,view,Int.add_zero] at a
  rw [sampled] at h
  exact ⟨a,transmitted h⟩

theorem termination (g : Port (source x (date m) k) (prepare 391 k y) b) :
    Gate.asked x (m+70*k) ∧ Gate.sample (run x (1048576*(m+70*k)))=b := by
  have h := restored g
  rw [←(samePhase m k).1] at h
  have a := (window h).1
  rw [receive,view,Int.add_zero] at a
  rw [sampled] at h
  exact ⟨a,transmitted h⟩

end Rule30.TrackChime.Courier
