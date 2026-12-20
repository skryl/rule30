import Rule30.TrackSpoolCross
import Rule30.CompassBellApertureSevenSoundPatch

/-!
Attach a fixed alarm to a chosen raw rightward ray at a chosen age.
The whole half-line from that ray eastward, at every age, stays on
the original trajectory. The western fitting uses only the earlier
samples from two rays. The interface tests the arriving bit in situ.
-/
namespace Rule30.LampStop.Spool
open TrackSpool.Cross (raw)
open TrackSpool.Window (downstream)
open Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal.Latch (fit fitted)
set_option Elab.async false
set_option maxHeartbeats 2600000

def mouth (t : Nat) := Shell.base t 0+33
def ray (t : Nat) := mouth t-↑t
def mount (t : Nat) (x : Row) :=
  fit x t (Shell.base t 0+32) (Canal.lay (Shell.base t 0) 6 Shell.plate)
def signal (t : Nat) (x : Row) := raw x t (ray t)

variable {x y : Row} {t : Nat} {i : Int} {a : Bool}

theorem location (t : Nat) : ray t=40*↑t+320 := by
  unfold ray mouth Shell.base Shell.distance Canal.site
  omega

theorem above (x : Row) (t : Nat) (h : ray t≤i) : mount t x i=x i :=
  (fitted x t (Shell.base t 0+32) (Canal.lay (Shell.base t 0) 6 Shell.plate)).2
    0 (by omega) _ (by unfold ray mouth at h;omega)

/-- The entire sequence of the moving source is preserved, including
any observations later than the launch of the leftward alarm. -/
theorem intact (x : Row) (t s : Nat) (h : ray t≤i) :
    raw (mount t x) s i=raw x s i :=
  downstream (s:=ray t-1) (fun _ m => above _ _ (by omega)) _ _ (by omega)

theorem waiting (x : Row) (t : Nat) :
    Shell.Prepared (run (mount t x) t) (Shell.base t 0) := by
  have q := (fitted x t (Shell.base t 0+32) (Canal.lay (Shell.base t 0) 6 Shell.plate)).1
  constructor
  · intro i
    rw [mount,q]
    let j := Shell.base t 0-↑i
    change (if j≤Shell.base t 0+32 then Canal.lay (Shell.base t 0) 6 Shell.plate j
            else run x t j)=_
    rw [if_pos (by unfold j;omega)]
    exact Canal.lower _ _ _ i
  intro i l
  rw [mount,q]
  let j := Shell.base t 0+1+↑i
  change _=(if j≤Shell.base t 0+32 then Canal.lay (Shell.base t 0) 6 Shell.plate j
            else run x t j)
  rw [if_pos (by unfold j;omega)]
  exact (Canal.upper _ _ _ i).symm

theorem loaded (x : Row) (t : Nat) :
    Shell.At (mount t x) t 0 (signal t x) := by
  have v := intact x t t (Int.le_refl (ray t))
  rw [raw,ray,Int.sub_add_cancel,mouth] at v
  exact ⟨waiting _ _,v⟩

theorem left (x : Row) (t : Nat) : Canal.Lower (mount t x) 0 0 := Shell.start (loaded x t)

theorem decision (x : Row) (t : Nat) :
    (alarmBit.eventually (mount t x) ↔ signal t x=true) ∧
    (Failed (mount t x) ↔ signal t x=true) := Shell.verdict (loaded x t)

theorem exact (h : signal t x=a) :
    (a=true → Break (mount t x) (130*t+961)) ∧
    (a=false → Rings (mount t x)) := by
  have q := loaded x t
  rw [h] at q
  constructor
  · intro b
    rw [b] at q
    exact Shell.broken q
  intro b
  rw [b] at q
  exact Shell.silent q

/-- Even the entire eastern tail may be changed at release. The one
boundary site alone then decides the stationary response. -/
theorem contact (x : Row) (t : Nat) (h : ∀i<mouth t,y i=run (mount t x) t i) :
    (alarmBit.eventually y ↔ y (mouth t)=true) ∧
    (y (mouth t)=false → Landing.InPhase y t) :=
  Shell.control (Shell.same (waiting x t) h)

private theorem depends {s : Int} (z : Row)
    (h : ∀ j<t,∀ d : Int,0≤d → d≤1 →
      raw x j (s-↑t+1+d)=raw y j (s-↑t+1+d)) (l : i≤s-↑t) :
    fit x t s z i=fit y t s z i := by
  induction t generalizing s z with
  | zero =>
    rw [fit,fit]
    change (if i≤s then z i else x i)=(if i≤s then z i else y i)
    rw [if_pos (by omega),if_pos (by omega)]
  | succ t ih =>
    have u := h t (by omega) 0 (by decide) (by decide)
    have v := h t (by omega) 1 (by decide) (by decide)
    rw [raw,raw,show s-↑(t+1:Nat)+1+0+↑t=s by omega] at u
    rw [raw,raw,show s-↑(t+1:Nat)+1+1+↑t=s+1 by omega] at v
    rw [fit,fit,u,v]
    apply ih _ _ (by omega)
    intro j m d a b
    rw [show s-1-↑t+1+d=s-↑(t+1:Nat)+1+d by omega]
    exact h j (by omega) d a b

/-- No sample at the deciding time is used in the western fitting.
Earlier histories can depend on the data and need not agree. -/
theorem earlier (h : ∀ j<t,∀ d : Int,0≤d → d≤1 →
    raw x j (ray t+d)=raw y j (ray t+d)) (l : i<ray t) :
    mount t x i=mount t y i := by
  apply depends _ _ (by unfold ray mouth at l;omega)
  intro j m d a b
  rw [show Shell.base t 0+32-↑t+1+d=ray t+d by unfold ray mouth;omega]
  exact h j m d a b

end Rule30.LampStop.Spool
