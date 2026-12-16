import Rule30.FlarePinAlarm
import Rule30.FlareBeamLaunch

/-! Mount any prescribed source sample. The choice of site and
observation time is external. No continuation east of the contact
or observed bit is supplied to the western template. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a : Int} {b : Bool} {t u n m k : Nat}

variable {i j : Int}

def place (t : Nat) : Int := 32*↑t+180+(54-71*↑t-180)%143
def shift (t : Nat) (i : Int) := place t-i
def sender (x : Row) (t : Nat) (i : Int) := Beam.east x (shift t i)
def connect (x : Row) (t : Nat) (i : Int) := install (sender x t i) t (place t)
def due (t : Nat) := t+2*(place t).toNat-3

theorem ready (t : Nat) : Fits t (place t) := by unfold Fits place;omega

theorem cover (x : Row) (t : Nat) (i : Int) :
    Port (run (connect x t i) t) (place t) := holds ..

theorem original (x : Row) (t : Nat) (i : Int) (u : Nat) (j : Int)
    (h : i-↑t≤j-↑u) : run (connect x t i) u (j+shift t i)=run x u j := by
  rw [connect,rays _ _ _ _ _ (by unfold shift;omega),sender,Beam.translate,Int.add_sub_cancel]

theorem reads (x : Row) (t : Nat) (i : Int) :
    run (connect x t i) t (place t)=run x t i := by
  have h := original x t i t i (Int.le_refl _)
  rwa [show i+shift t i=place t by unfold shift;omega] at h

theorem detects (x : Row) (t : Nat) (i : Int) :
    Column.detects (connect x t i) ↔ run x t i=true := by
  rw [alarm (ready t) (cover ..),reads]

theorem permanent (h : run x t i=false) : Column.Heartbeat.intact (connect x t i) :=
  clock (ready t) (cover ..) ((reads ..).trans h)

theorem hit (h : run x t i=true) :
    Column.initialPair (connect x t i) (due t-1) ∧
    Column.Heartbeat.breaks (connect x t i) (due t) := by
  rw [due,show ∀d : Nat,d-3-1=d-4 by intro d;omega]
  exact arrival (ready t) (cover ..) ((reads ..).trans h)

theorem heard (x : Row) (t : Nat) (i : Int) (u : Nat) :
    Column.Heartbeat.breaks (connect x t i) u ↔ run x t i=true ∧ due t=u := by
  have g := (ready t).ready (cover x t i)
  constructor
  · intro e
    have y := (Column.Heartbeat.first_miss g).mp e
    have z := (detects x t i).mp ((Column.equivalence g).mpr y.rings)
    exact ⟨z,Nat.succ.inj (((Column.Heartbeat.first_miss g).mp (hit z).2).unique y)⟩
  rintro ⟨h,rfl⟩
  exact (hit h).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
