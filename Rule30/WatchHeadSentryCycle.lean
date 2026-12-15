import Rule30.WatchHeadSentryLift

/-! The same autonomous twenty-tick update, including ordinary ticks inside a round. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (clock build)

def installed (y : Nat) := build (Watched.Control.ground 0) (pack y)
def word (y : Nat) : Nat → Nat
  | 0 => pack y
  | t+1 => Watched.tick (clock t) (word y t)

def advance (y : Nat) := word y 20/2^28

theorem step (t x : Nat) (s : clock t=false → x.testBit 0=false) :
    Rule30.step (build (Watched.Control.ground t) x)=build (Watched.Control.ground (t+1)) (Watched.tick (clock t) x) := by
  have a := Watched.Control.one (Watched.Control.ground (t+1)) (clock t) x s
  rw [Watched.Control.restore] at a
  exact a

theorem stage {y : Nat} (h : valid y) (t : Nat) (l : t<20) :
    accepts (active y) t (word y t) ∧
    run (installed y) t=build (Watched.Control.ground t) (word y t) := by
  induction t with
  | zero => exact ⟨initialized h,rfl⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have f := close (by omega) a
    rw [run,b,step _ _ f.1,word]
    exact ⟨f.2.2.2.resolve_left (by omega),rfl⟩

theorem restored {y : Nat} (h : valid y) (e : active y=false) :
    valid (advance y) ∧ run (installed y) 20=installed (advance y) := by
  obtain ⟨a,b⟩ := stage h 19 (by decide)
  have f := close (by decide) a
  have g : accepts (active y) 20 (word y 20) :=
    f.2.2.2.resolve_left (by simp [e])
  rw [accepts,if_pos rfl] at g
  have j : word y 20=pack (advance y) := by rw [pack,advance,←g.1,Nat.mod_add_div]
  have k : Watched.Control.ground 20=Watched.Control.ground 0 :=
    (Watched.Control.period 10).trans (Watched.Control.period 0)
  refine ⟨g.2,?_⟩
  rw [show 20=19+1 by decide,run,b,step _ _ f.1,←word,k,j]
  rfl

theorem loaded (y i : Nat) :
    installed y (29+↑i)=y.testBit i := by
  rw [installed,show (29:Int)+↑i=1+↑(28+i:Nat) by omega,Watched.Control.right,
    ←Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
    show pack y/2^28=y by unfold pack core;omega]

theorem same (y : Nat) :
    installed y=waiting (pack y) := rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
