import Rule30.QueueVetoSailCourse

/-! The eastern bank and its moving rays are causally unaffected
by either edit. Both fixed tails persist at the second contact. -/
namespace Rule30.QueueVeto.Sail
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)
open HiddenTile.Ivy.Fifo (cursor table)

namespace Job

variable (u : Job)

theorem upperChange {t n : Nat} (h : plan u.a u.b u.i u.j t=some n) :
    6+n≤36+t := by
  unfold plan at h
  split at h
  · cases h;omega
  split at h
  · cases h;omega
  contradiction

theorem east (t : Nat) (x : Int) (l : 36+↑t<x) :
    u.movie t x=run u.raw t x := by
  unfold movie
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have h : step (path u.raw (plan u.a u.b u.i u.j) t) x=step (run u.raw t) x := by
      rw [step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rw [path,run]
    cases e : plan u.a u.b u.i u.j (t+1) with
    | none => exact h
    | some k =>
      have f := u.upperChange e
      simp only [Tidepool.Watch.flip,if_neg (by omega : x≠6+↑k),h]

theorem west (t : Nat) (x : Int) (l : x+↑t<0) :
    u.movie t x=bit (135+x+39*↑t) := by
  unfold movie
  induction t generalizing x with
  | zero =>
    rw [path,raw,Surf.west _ _ _ _ (by omega),Swell.row,Tidepool.input,if_pos (by omega)]
    congr 1
    omega
  | succ t ih =>
    have h : step (path u.raw (plan u.a u.b u.i u.j) t) x=bit (135+x+39*↑(t+1:Nat)) := by
      rw [step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
        show 135+(x-1)+39*↑t=135+x+39*↑t-1 by omega,
        show 135+(x+1)+39*↑t=135+x+39*↑t+1 by omega,tick]
      congr 1
      omega
    rw [path]
    cases e : plan u.a u.b u.i u.j (t+1) with
    | none => exact h
    | some k => simp only [Tidepool.Watch.flip,if_neg (by omega : x≠6+↑k),h]

def left : Int := -88-39*↑u.contact
def right : Int := 39+Surf.shift u.w+↑u.contact

theorem western : Base u.post u.left 47 := by
  intro x g
  unfold post left at *
  rw [u.west _ _ (by omega)]
  congr 1
  omega

theorem blank (x : Int) (l : x>u.right) : u.post x=false := by
  have z := Surf.separated u.w
  unfold post right at *
  rw [u.east _ _ (by omega)]
  have e : Ruler.frame u.raw u.contact (x-↑u.contact)=
      Ruler.frame (fun _ => false) u.contact (x-↑u.contact) :=
    Ruler.same (a:=40+Surf.shift u.w) (fun k h => Surf.blank u.a u.b u.w k (by omega))
      _ _ (by omega)
  have f (n : Nat) (r : Int) : run (fun _ => false) n r=false := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih => rw [run,step,ih,ih,ih];rfl
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,f] at e
  exact e

def clock := Surf.driver u.post u.left u.right
  (by have := Surf.separated u.w;unfold left right;omega) u.western u.blank

theorem edge (k : Nat) :
    Rightmost (Ruler.frame u.post (2^k)) u.post (u.clock.tap k) := by
  have z := u.clock.change k
  rw [Clock.row,show u.clock.P=1 from rfl,Nat.one_mul] at z
  exact z

end Job

end Rule30.QueueVeto.Sail
