import Rule30.WatchHeadCanalTrain

/-! One preselected inspection. The entire moving ray from the
inspected tap upwards is preserved, even after the readout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open Compass.Pulse (Word)
open Ruler (frame)
open HeadContact (Train)

def translate (r : Int) (x : Row) : Row := fun i => x (i-r)

theorem move (r : Int) (x : Row) (t : Nat) :
    run (translate r x) t=translate r (run x t) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [run,ih,run]
    funext i
    rw [Rule30.step,translate,translate,translate,translate,Rule30.step,
      show i-1-r=i-r-1 by omega,show i+1-r=i-r+1 by omega]

structure Slot where
  z : Word
  j : Nat
  u : Nat
  n : Nat

namespace Slot
variable (s : Slot)

def time := (train s.z).period*s.u
def base := origin s.time s.n
def pin := s.base+31-↑s.time
def root := s.pin-(train s.z).ray (s.j+1)

def source (w : Word) := translate s.root ((train s.z).phase (age s.j w))
def row (w : Word) := mount (s.source w) s.time s.n

theorem top (w : Word) (i : Int) (l : s.pin≤i) :
    s.row w i=s.source w i := by
  have q := (mounted (s.source w) s.time s.n).2.2 0 (Nat.zero_le _) i
  exact q (by unfold pin base at l;omega)

theorem high (w : Word) (m : Nat) (i : Int) (l : s.pin≤i) :
    frame (s.row w) ((train s.z).period*m) i=
      (train s.z).phase (age s.j w+m) (i-s.root) := by
  rw [Ruler.same (s.top w) _ _ l,source,frame,move,translate,
    (train s.z).phase_add,frame,show i+↑((train s.z).period*m)-s.root=
      i-s.root+↑((train s.z).period*m) by omega]

theorem range : s.pin<s.root := by
  have a := ((train s.z).bounds (s.j+1)).1
  unfold root Train.ray
  rw [show (train s.z).site=0 by rfl]
  omega

theorem intact (w : Word) (m : Nat) (i : Int) (l : s.root≤i) :
    frame (s.row w) ((train s.z).period*m) i=translate s.root (seed s.z) i := by
  rw [s.high _ _ _ (Int.le_trans (Int.le_of_lt s.range) l),
      (train s.z).reset _ _ (by change 0≤i-s.root;omega)]
  rfl

theorem intactZero (w : Word) (i : Int) (l : s.root≤i) :
    s.row w i=translate s.root (seed s.z) i := by
  have h := s.intact w 0 i l
  rwa [Nat.mul_zero,Ruler.origin] at h

theorem back (w : Word) : Lower (s.row w) (site s.n) 0 :=
  initial (mounted (s.source w) s.time s.n).1

theorem input {w v : Word} {a : Bool} (h : launch 0 w+s.u=launch s.j (a::v)) (hj : 4≤s.j) :
    Input (run (s.row w) s.time) s.base a := by
  obtain ⟨l,f,_⟩ := mounted (s.source w) s.time s.n
  apply assemble (x:=run (s.row w) s.time) (b:=s.base) l f
  · have q := s.high w s.u s.pin (Int.le_refl _)
    rw [frame,show (train s.z).period*s.u=s.time from rfl,
      show s.pin+↑s.time=s.base+31 by unfold pin;omega,show s.pin-s.root=(train s.z).ray (s.j+1) by unfold root;omega,
      tapRead _ h] at q
    exact q
  intro i lo hi
  have q := s.high w s.u (i-↑s.time) (by unfold pin;omega)
  rw [frame,show (train s.z).period*s.u=s.time from rfl,Int.sub_add_cancel] at q
  rw [q]
  apply cleared _ h hj <;> unfold root pin <;> omega

theorem reading {w v : Word} {a : Bool} (h : launch 0 w+s.u=launch s.j (a::v)) (hj : 4≤s.j) :
    (Watched.alarm.eventually (s.row w) ↔ a=true) ∧
    (a=true → Watched.Control.First (s.row w) (s.time+(55+129*distance s.time s.n))) ∧
    (∀ b : Bool, Watched.alarm.eventually (trial (run (s.row w) s.time) (s.base+31) b) ↔ b=true) := by
  have q := s.input h hj
  refine ⟨?_,fun e => first (e ▸ q),fun b => verdict (change q b)⟩
  cases a
  · exact iff_of_false (never q) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨_,(first q).1⟩⟩

end Slot
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
