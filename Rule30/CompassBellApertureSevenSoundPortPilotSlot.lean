import Rule30.CompassBellApertureSevenSoundPortPilotWall
import Rule30.CompassBellApertureSevenSoundPortPilotPhase

/-! A plate for any program, address and elapsed age. The installer
never takes a tape at the selected age. It takes only the entry tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open Latch (train translate move)
open Ruler (frame)
open Watched.Control.Seven.Edge

structure Slot where
  z : Word
  j : Nat
  u : Nat
  n : Nat

namespace Slot
variable (s : Slot)

def factor := scale (train s.z) s.j
def age (w : Word) := s.factor*Queue.launch 0 w+offset (train s.z) s.j
def period := (train s.z).period*s.factor
def time := s.period*s.u
def base := station s.time s.n
def pin := s.base+31-↑s.time
def root := s.pin-(train s.z).ray (s.j+2)
def source (w : Word) := translate s.root ((train s.z).phase (s.age w))
def row (w : Word) := fit (s.source w) s.time s.n

theorem ready (w : Word) : Plate (run (s.row w) s.time) s.base :=
  (mounted _ _ _).1

theorem back (w : Word) : Lower (s.row w) 0 0 := armed (s.ready w)

theorem top (w : Word) (i : Int) (l : s.pin≤i) :
    s.row w i=s.source w i := by
  exact (mounted (s.source w) s.time s.n).2 0 (Nat.zero_le _) i
    (by unfold pin base at l;omega)

theorem high (w : Word) (m : Nat) (i : Int) (l : s.pin≤i) :
    frame (s.row w) ((train s.z).period*m) i=
      (train s.z).phase (s.age w+m) (i-s.root) := by
  rw [Ruler.same (s.top w) _ _ l,source,frame,move,translate,
    (train s.z).phase_add,frame,show i+↑((train s.z).period*m)-s.root=
      i-s.root+↑((train s.z).period*m) by omega]

theorem range : s.pin<s.root := by
  have a := ((train s.z).bounds (s.j+2)).1
  unfold root HeadContact.Train.ray
  rw [show (train s.z).site=0 by rfl]
  omega

theorem intact (w : Word) (m : Nat) (i : Int) (l : s.root≤i) :
    frame (s.row w) ((train s.z).period*m) i=translate s.root (Latch.seed s.z) i := by
  rw [s.high _ _ _ (Int.le_trans (Int.le_of_lt s.range) l),
      (train s.z).reset _ _ (by change 0≤i-s.root;omega)]
  rfl

theorem start (w : Word) (i : Int) (l : s.root≤i) :
    s.row w i=translate s.root (Latch.seed s.z) i := by
  have h := s.intact w 0 i l
  rwa [Nat.mul_zero,Ruler.origin] at h

variable {w v : Word}

theorem landed (a : Queue.launch 0 w+s.u=Queue.launch s.j v)
    (i : Int) (l : s.base+31≤i) :
    run (s.row w) s.time i=(train s.z).phase (rank (train s.z) s.j v)
      ((train s.z).ray (s.j+2)+(i-(s.base+31))) := by
  have q := s.high w (s.factor*s.u) (i-↑s.time) (by unfold pin;omega)
  have g : s.age w+s.factor*s.u=rank (train s.z) s.j v := by
    rw [age,rank,←a,←show s.factor=scale (train s.z) s.j from rfl,Nat.mul_add]
    omega
  rw [frame,←Nat.mul_assoc,show (train s.z).period*s.factor*s.u=s.time from rfl,
    Int.sub_add_cancel,g,show i-↑s.time-s.root=
      (train s.z).ray (s.j+2)+(i-(s.base+31)) by unfold root pin;omega] at q
  exact q

theorem tip (a : Queue.launch 0 w+s.u=Queue.launch s.j v) :
    run (s.row w) s.time (s.base+31)=v.isEmpty := by
  rw [s.landed a _ (Int.le_refl _),Int.sub_self,Int.add_zero,delimiter]

theorem cleared (a : Queue.launch 0 w+s.u=Queue.launch s.j []) :
    Clear (run (s.row w) s.time) s.base := by
  constructor <;> rw [s.landed a _ (by omega)] <;> apply openEnd <;> omega

theorem report (a : Queue.launch 0 w+s.u=Queue.launch s.j []) :
    Sound.Break (s.row w) (arrival s.time s.n+1) :=
  signal (s.ready w) (s.tip a) (s.cleared a)

theorem hush {b : Bool} (a : Queue.launch 0 w+s.u=Queue.launch s.j (b::v)) :
    Sound.Rings (s.row w) :=
  silent (s.ready w) (s.tip a)

theorem exact (a : Queue.launch 0 w+s.u=Queue.launch s.j v) :
    Sound.Failed (s.row w) ↔ v=[] := by
  cases v with
  | nil => exact iff_of_true (s.report a).failed rfl
  | cons b v => exact iff_of_false (s.hush a).safe.2 (by simp)

end Slot
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
