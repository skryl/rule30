import Rule30.TrackFlagClusterAddress

/-! The new windows are real observations at later ordinary
ticks of the same unmodified orbit. A multiple of a Queue
period preserves the entire needed eastern suffix, and the
moving-frame dependency is one-sided at every later tick. -/
namespace Rule30.TrackPairRead.Cluster
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open Queue (panel)
open TrackFlag.Glide (P pos)
open TrackFlag.Walk (edge epoch within exponent)
open TrackFlag.Slate.Shift (strobe)
set_option Elab.async false
set_option maxHeartbeats 1800000

def input (b m : Nat) (x : Row) (t : Nat) := run x t (address b m t)

def liftTime (p : CTS.Program) (m t : Nat) := origin (P p) m (epoch p t)+t

def replay (p : CTS.Program) (m : Nat) (f : Nat → Bool) (t : Nat) := f (liftTime p m t)

variable {p : CTS.Program} {m e t : Nat}

theorem suffix (p : CTS.Program) (w : Word) (m e : Nat) :
    let x := (Queue.code p).row w
    Shift.same (frame x (origin (P p) m e)) x (Solo.ray (e+1)) := by
  intro x i l
  have y := Serial.deep (panel p) (exponent (e+1))
  have z : (panel p).source=(-2:Int) := rfl
  have k : (panel p).tap (exponent (e+1))<i := by
    unfold Solo.ray Solo.depth Solo.span at l
    unfold exponent at y ⊢
    omega
  obtain ⟨j,h⟩ := multiple p m e
  unfold x
  rw [h,Queue.encoded,Queue.install,Queue.Panel.deck,edge,Nat.mul_assoc]
  change (panel p).after ((panel p).stream (Queue.launch 0 w)) (2^(exponent (e+1))*j) i=_
  rw [(panel p).clock]
  exact (panel p).periodic _ _ _ i k

theorem slot (p : CTS.Program) (m : Nat) (l : 0<epoch p t) :
    clock (P p) m (liftTime p m t)=epoch p t := by
  apply current (pos p) l (Nat.le_add_right ..)
  have y := step (pos p) m l
  have u := enough p (epoch p t)
  have a := ((within p (epoch p t) t).mp rfl).2
  omega

theorem projected (p : CTS.Program) (m : Nat) (l : 0<epoch p t) :
    path p m (liftTime p m t)-↑(liftTime p m t)=Solo.path p t-↑t := by
  dsimp only [path,level,Solo.path,Solo.level]
  rw [slot p m l]
  unfold liftTime
  rw [Nat.add_sub_cancel_left]
  omega

theorem observed (p : CTS.Program) (w : Word) (m : Nat) (l : 0<epoch p t) :
    let x := (Queue.code p).row w
    replay p m (input (strobe p) m x) t=Solo.input (strobe p) x t := by
  let x := (Queue.code p).row w
  let i := Solo.path p t-↑t
  have b : Solo.ray (epoch p t+1)≤i := by
    dsimp only [i,Solo.path,Solo.ray,Solo.level,Solo.amount]
    have v := Solo.distance (epoch p t)
    omega
  have h := Shift.forward (suffix p w m (epoch p t)) t i b
  rw [←Ruler.add] at h
  change frame x (liftTime p m t) i=frame x t i at h
  dsimp only [replay,input,Solo.input]
  rw [correct,Solo.addressCorrect]
  rw [frame,frame,show i+↑(liftTime p m t)=path p m (liftTime p m t) by
    change Solo.path p t-↑t+_=_;rw [←projected p m l];omega,
    show i+↑t=Solo.path p t by unfold i;omega] at h
  exact h

end Rule30.TrackPairRead.Cluster
