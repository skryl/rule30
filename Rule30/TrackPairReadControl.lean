import Rule30.TrackPairReadStretchResult
import Rule30.CompassQueueFlareMillMotion

/-! A negative control for externally addressed paths.

Translate the ordinary finite patch by a computable amount, without
adding or removing any bit. The possible placements have disjoint
supports. Both a Rule 30 orbit and Rule 240 (a mere right shift)
give exactly the same observation stream in the following construction.
This will isolate what a time-only address can do on its own. -/
namespace Rule30.TrackPairRead.Control
open Rotor.Front.Pair.Compass
open Queue (panel body stop)
open Pulse (Word)
open Queue.Flare.Mill (slide slideRun)
set_option Elab.async false
set_option maxHeartbeats 1800000

def span (p : CTS.Program) := 8*((panel p).P+1)
def dist (p : CTS.Program) (a : Nat) := span p*a*a
def code (p : CTS.Program) : Encoding where
  left := (Queue.code p).left
  right := (Queue.code p).right
  start w := (Queue.code p).start w-(dist p (body w):Int)
  data := (Queue.code p).data

theorem moved (p : CTS.Program) (w : Word) :
    (code p).row w=slide ((Queue.code p).row w) (dist p (body w)) := by
  funext i
  simp only [Encoding.row,code,slide,show (i<(Queue.code p).start w-(↑(dist p (body w)):Int))=(i+(↑(dist p (body w)):Int)<(Queue.code p).start w) by
    apply propext;omega,show i-((Queue.code p).start w-(↑(dist p (body w)):Int))=i+(↑(dist p (body w)):Int)-(Queue.code p).start w by omega,
    show (Queue.code p).start w-(↑(dist p (body w)):Int)-i=(Queue.code p).start w-(i+(↑(dist p (body w)):Int)) by omega]

theorem sameOrbit (p : CTS.Program) (w : Word) (t : Nat) (i : Int) :
    run ((code p).row w) t i=run ((Queue.code p).row w) t (i+dist p (body w)) := by
  rw [moved,slideRun]
  rfl

theorem stopBound (p : CTS.Program) : stop p≤↑(panel p).P := by
  have u := Four.enough p
  unfold Four.stride at u
  have a := Wide.periodBound p
  rw [←Queue.length] at a
  unfold stop
  omega

theorem farther (p : CTS.Program) {a b : Nat} (h : a≤b) : dist p a≤dist p b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h

theorem gap (p : CTS.Program) (a : Nat) :
    dist p a+span p*(a+1)≤dist p (a+1) := by
  unfold dist
  rw [Nat.mul_succ (span p*(a+1)),Nat.mul_succ (span p),Nat.add_mul]
  omega

def site (p : CTS.Program) (a : Nat) : Int := stop p-dist p a

theorem tooFar (p : CTS.Program) (w : Word) {a : Nat} (h : body w<a) :
    site p a+↑(dist p (body w))<Queue.start p w := by
  have d := Nat.le_trans (gap p (body w)) (farther p h)
  have s := stopBound p
  rw [span,Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at d
  have g := Nat.le_mul_of_pos_right (panel p).P (show 0<body w+1 by omega)
  rw [site,Queue.start,Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul]
  omega

theorem tooNear (p : CTS.Program) (w : Word) {a : Nat} (h : a<body w) :
    stop p<site p a+↑(dist p (body w)) := by
  have d := Nat.le_trans (gap p a) (farther p h)
  have b : 0<span p*(a+1) := Nat.mul_pos (by unfold span;omega) (by omega)
  unfold site
  omega

theorem selected (p : CTS.Program) (w : Word) (a : Nat) :
    (code p).row w (site p a)=true ↔ body w=a := by
  rw [moved,slide]
  by_cases e : body w=a
  · rw [e,site,Int.sub_add_cancel]
    exact iff_of_true (by simpa [Four.fixed,run] using Four.edge p w true 0) rfl
  have v := Queue.outside p w (site p a+dist p (body w))
    (by cases Nat.lt_or_gt_of_ne e with
        | inl l => exact .inl (tooFar p w l)
        | inr l => exact .inr (tooNear p w l))
  rw [Queue.encoded,v]
  simp [e]

def drift (x : Row) (t : Nat) : Row := fun i => x (i-t)

theorem shiftStep (x : Row) (t : Nat) (i : Int) :
    drift x (t+1) i=drift x t (i-1) := by
  unfold drift
  congr 1
  omega

end Rule30.TrackPairRead.Control
