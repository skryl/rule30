import Rule30.CopperGuardTrackTime
import Rule30.CopperGuardDuetSimulation
/-!
Install a four-state pass beside the real eight-phase source.
Each input bit is copied directly from a power-of-two position.
The first h+1 transitions may be any four-state maps. The final
one reports the selected lane and an independent predicate of
the accumulated state. The row never calls the state evaluator.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

structure Driver where
  seed : State
  step : Nat → Bool → Map
  report : Bool → State → Bool

def pair (x y : Bool) : State := ⟨x.toNat+2*y.toNat,by cases x <;> cases y <;> decide⟩

theorem bits (x y : Bool) : primary (pair x y)=x ∧ second (pair x y)=y := by
  cases x <;> cases y <;> exact ⟨rfl,rfl⟩

variable (d : Driver) (w : Word)

def train : Nat → List Map
  | 0 => []
  | i+1 => train i++[d.step i (sample w i)]

def project (a : Bool) : Map := fun i => pair (!a) (d.report a i)
def maps (h : Nat) := train d w (h+1)++[project d (chosen w h)]
def result (i : Nat) := compute (train d w i) d.seed

theorem applyLast (fs : List Map) (f : Map) (s : State) :
    compute (fs++[f]) s=f (compute fs s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons a fs ih => rw [List.cons_append,compute,compute,ih]

theorem update (i : Nat) : result d w (i+1)=d.step i (sample w i) (result d w i) :=
  applyLast _ _ _

theorem count (i : Nat) : (train d w i).length=i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [train,List.length_append,ih,List.length_singleton]

theorem span (h : Nat) : (maps d w h).length=h+2 := by
  rw [maps,List.length_append,count,List.length_singleton]

theorem decisions (h : Nat) :
    primary (compute (maps d w h) d.seed)=(!chosen w h) ∧
    second (compute (maps d w h) d.seed)=d.report (chosen w h) (result d w (h+1)) := by
  rw [maps,applyLast]
  exact bits _ _

theorem parts {i h : Nat} (l : i≤h+1) :
    ∃ g, maps d w h=train d w i++g ∧ g.length=h+2-i := by
  have a (n : Nat) (e : i≤n) : ∃ u,train d w n=train d w i++u := by
    induction n with
    | zero =>
      rw [show i=0 by omega]
      exact ⟨[],rfl⟩
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le e with rfl|e
      · exact ⟨[],(List.append_nil _).symm⟩
      obtain ⟨u,z⟩ := ih (by omega)
      rw [train,z,List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨u,z⟩ := a _ l
  refine ⟨u++[project d (chosen w h)],by rw [maps,z,List.append_assoc],?_⟩
  have f := congrArg List.length z
  rw [count,List.length_append,count] at f
  rw [List.length_append,List.length_singleton]
  omega

end Rule30.Copper.GuardTrack
