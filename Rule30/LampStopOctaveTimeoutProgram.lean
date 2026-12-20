import Rule30.LampStopOctaveTimeoutStage
import Rule30.GridRevisitPhaseInfluence

/-!
Every member of a finite instruction stream uses its predecessor's
generated phase and charge. The receiver at the end is stationary and
checked at every time, including all prelaunch times. The number of
stages is part of the finite initial program.
-/
namespace Rule30.LampStop.Octave.Timeout
open HiddenFollow.Phase hiding distance
open Grid.Revisit.PhaseCounter
open HiddenTile.Restart (under Past base)
open HiddenTile.Register (detector)
open Ruler (frame)

def Count.accept (c : Count) := decide (c.excess=0) && c.bit

theorem At.raw {x : Row} {j : Int} {c : Count} (u : At x j c) :
    x j=(!c.accept) := by
  by_cases a : c.excess=0 ∧ c.bit=true
  · have z := u.2.1
    rw [a.1,a.2,show 34*0+Fork.lag true=0 by decide,Ruler.origin] at z
    have b := z 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at b
    rw [b,Count.accept,a.1,a.2]
    rfl
  have l : 0<34*c.excess+Fork.lag c.bit := by
    cases f : c.bit <;> simp [Fork.lag,f] at a ⊢ <;> omega
  have y := u.1 0 l
  rw [Ruler.origin] at y
  obtain ⟨q,v,e⟩ := y.small
  have b := v 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at b
  have z : c.accept=false := Bool.eq_false_iff.mpr (by simpa [Count.accept] using a)
  rw [b,z]
  exact (by decide : ∀q : Fin 4,eff q.val=pair 18 → q.val.testBit 0=true) q e

def duration : List Stage → Nat
  | [] => 0
  | a::v => a.duration+duration v

def distance : List Stage → Int
  | [] => 0
  | a::v => a.distance+distance v

def execute (c : Count) : List Stage → Count
  | [] => c
  | a::v => execute (a.action c) v

def tape (j : Int) (y : Row) : List Stage → Row
  | [] => y
  | a::v => a.tape j (tape (j-a.distance) y v)

def origin (D : Nat) (v : List Stage) := Dock.port D+distance v
def program (D : Nat) (v : List Stage) := tape (origin D v) (Dock.terminal D) v

variable {D t : Nat} {x y : Row} {j : Int} {c : Count} {v : List Stage}

theorem through (h : ∀i,i<j → x i=tape j y v i) (u : At x j c) :
    At (run x (duration v)) (j-distance v) (execute c v) ∧
    ∀i,i<j-distance v → run x (duration v) i=y i := by
  induction v generalizing x j c with
  | nil => simpa [duration,distance,execute,run] using And.intro u h
  | cons a v ih =>
    rw [duration,distance,execute,run_add,show j-(a.distance+distance v)=j-a.distance-distance v by omega]
    obtain ⟨b,w⟩ := Stage.step (a:=a) h u
    exact ih w b

theorem cover {i : Int} (h : Past y i) (l : i≤j-distance v) :
    Past (tape j y v) (i-4*↑(duration v)) := by
  induction v generalizing j with
  | nil => simpa [tape,duration] using h
  | cons a v ih =>
    rw [distance] at l
    rw [duration,tape,show i-4*↑(a.duration+duration v:Nat)=i-4*↑(duration v)-4*↑a.duration by omega]
    apply Stage.background (ih (by omega))
    have d : 0≤distance v+4*↑(duration v) := by
      clear l ih
      induction v with
      | nil => simp [distance,duration]
      | cons b v ih =>
        rw [distance,duration,Stage.distance]
        omega
    omega

def limit (D : Nat) (v : List Stage) :=
  base (HiddenTile.Turn.extent (Dock.size D) 78)-4*↑(duration v)

theorem exterior (D : Nat) (v : List Stage) : Past (program D v) (limit D v) := by
  have y : Past (Dock.terminal D) (base (HiddenTile.Turn.extent (Dock.size D) 78)) :=
    HiddenTile.Turn.west (Dock.size D) [Dock.invert]
  exact cover y (by
    unfold origin base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port HiddenTile.Buffer.center
    omega)

theorem detect (e : t+duration v=D)
    (h : ∀i,i<origin D v → run x t i=program D v i)
    (u : At (run x t) (origin D v) c) (s : Nat) :
    detector.fires (run x s) ↔ s=Dock.date D ∧ (execute c v).accept=true := by
  obtain ⟨r,w⟩ := through (v:=v) h u
  rw [show origin D v-distance v=Dock.port D by unfold origin;omega,←run_add,e] at r w
  rw [Sentry.reached (k:=0) (Nat.zero_le _) w,Nat.sub_zero,r.raw]
  simp

end Rule30.LampStop.Octave.Timeout
