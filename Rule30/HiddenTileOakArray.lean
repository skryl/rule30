import Rule30.HiddenTileOakPast
import Rule30.HiddenTileOakEffect
import Rule30.HiddenTileOakAlarm

/-! An array of n complete turns and a final Queue job. Its last
eastbound marker continues over stock without a subsequent array.
The sensor remains at site −8720 for all time. -/
namespace Rule30.HiddenTile.Oak
open Two.Feedback.Five
open Routing.Op (LeftEq)
open Ash (period probe sample)
open Fir (view)

def build (m : Menu) (k : Nat) : Nat → Row
  | 0 => cover (m k) terminal
  | d+1 => (turn (m k)).make (build m (k+1) d)

def base (m : Menu) (n k : Nat) := build m k (n-k)
def port (m : Menu) (n k : Nat) :=
  if k<n then drive.make (base m n (k+1)) else terminal

def launchRow (m : Menu) (n : Nat) (s : Bool) : Row := fun i =>
  if i<0 then base m n 0 i else if i=0 then s else decide (i=1)

def Loaded (m : Menu) (n k : Nat) (x : Row) := LeftEq x (base m n k)
def Egress (m : Menu) (n k : Nat) (x : Row) (s : Bool) :=
  LeftEq x (port m n k) ∧ x 0=(!s) ∧ x 1=true

variable {x : Row} {m : Menu} {n k i t : Nat} {s : Bool}

theorem installedRow (m : Menu) (n : Nat) (s : Bool) :
    Loaded m n 0 (launchRow m n s) ∧ launchRow m n s 0=s :=
  ⟨fun _ hi => if_pos hi,by simp [launchRow]⟩

theorem Loaded.prefix (g : Loaded m n k x) : LeftEq x (cover (m k) (port m n k)) := by
  unfold Loaded base at g
  rw [port]
  split
  · rw [show n-k=n-(k+1)+1 by omega,build] at g
    exact g
  rw [show n-k=0 by omega,build] at g
  exact g

theorem Loaded.launch (g : Loaded m n k x) : Egress m n k (out x) ((m k).use (x 0)) :=
  emitted g.prefix

theorem Loaded.inputs (g : Loaded m n k x) :
    Spruce.Window (window x) ((m k).use (x 0)) := raw g.prefix

theorem Egress.depart (g : Egress m n k x s) (l : k<n) :
    LeftEq x (drive.make (base m n (k+1))) := by
  have h := g.1
  rwa [port,if_pos l] at h

theorem Egress.land (g : Egress m n k x s) (l : k<n) :
    Loaded m n (k+1) (drive.exit x) ∧ drive.exit x 0=s := by
  obtain ⟨_,a,h,_⟩ := drive.send (g.depart l) g.2.2
  rw [action,g.2.1,Bool.not_not] at h
  exact ⟨a,h⟩

theorem Egress.end (g : Egress m n n x s) : Last x s := by
  rw [Egress,port,if_neg (by omega)] at g
  exact g

theorem Egress.wave (g : Egress m n k x s) (l : k<n) (a : t≤121714) :
    run x t (-23)=Oak.wave s t := by
  have z : LeftEq x (Rearm.tile (Ash.command true) (base m n (k+1))) := g.depart l
  have q := (Rearm.tile.load z g.2.2).1
  have f : Rearm.align x (Ash.command true)=view x (-Rearm.pin 1) := by
    funext i
    exact congrArg x (Int.add_comm i _)
  rw [f] at q
  change Rearm.Armed (view x (-Rearm.pin 1)) 1 at q
  have v : view x (-Rearm.pin 1) (Rearm.pin 1)=(!s) := by
    rw [view,show -Rearm.pin 1+Rearm.pin 1=0 by omega,g.2.1]
  have e : run (view x (-Rearm.pin 1)) t (probe 1)=run x t (-23) := by
    rw [Fir.view_run,view,show -Rearm.pin 1+probe 1= -23 by unfold probe;omega]
  rw [←e,Oak.wave]
  split
  · rw [Ash.scanned q.feed (by assumption),v]
  exact Ash.passed q.feed v (by unfold Rearm.elapsed;split <;> omega)
    (by unfold probe Rearm.pin Rearm.stop;omega)

theorem Loaded.step (g : Loaded m n k x) (l : k<n) :
    Loaded m n (k+1) (run x period) ∧ run x period 0=(m k).use (x 0) := by
  have z := g.launch.land l
  rwa [home] at z

theorem Loaded.live (g : Loaded m n 0 x) (l : i≤n) :
    Loaded m n i (gate x i) ∧ gate x i 0=state m (x 0) i := by
  induction i with
  | zero => exact ⟨g,rfl⟩
  | succ i ih =>
    obtain ⟨q,e⟩ := ih (by omega)
    rw [advance,state,←e]
    exact q.step l

theorem Loaded.window (g : Loaded m n 0 x) (l : i≤n) :
    Spruce.Window (tape x i) (state m (x 0) (i+1)) := by
  obtain ⟨q,e⟩ := g.live l
  rw [state,←e]
  exact q.inputs

theorem Loaded.marked (g : Loaded m n 0 x) (l : i≤n) :
    Oak.marked x i ↔ state m (x 0) (i+1)=true :=
  (Cedar.transcript (g.window l) 0).2.2.2.2.2

end Rule30.HiddenTile.Oak
