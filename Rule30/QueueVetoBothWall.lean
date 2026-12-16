import Rule30.QueueVetoBothClock

/-! A Tidepool invariant for any succession of remote edits.
At each restart the stationary source has its eleven-tick guard
and the installed western receiver has its original prehistory. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open Tidepool (Pool)

def shift := Pin.shift date 6
def boundary (u : Nat) := 6-(date:Int)+↑u

def East (u : Nat) (x y : Row) := ∀j≥boundary u,y (j+shift)=x j

structure Coupled (z : Row) (u : Nat) (x y : Row) : Prop where
  upper : East u x y
  lower : ∀j<boundary u,y (j+shift)=run (Tidepool.install date z) u (j+shift)

def touch (x : Row) (u : Nat) (i : Int) (v : Bool) :=
  if v then veto x u i else run x u

variable {x y z : Row} {u d k n : Nat} {a : Int}

theorem untouched (x : Row) (u : Nat) (a : Int) (v : Bool) (j : Int) (h : j+↑n<a) :
    run (touch x u a v) n j=run x (u+n) j := by
  cases v
  · exact (congrFun (run_add x u n) j).symm
  exact Tidepool.clear x u n h

theorem fresh (q : Pool x) (h : (d+k)%11=0) (r : 8+↑k≤a) (v : Bool) :
    Pool (run (touch x d a v) k) := by
  cases v
  · rw [touch,if_neg (by decide),←run_add]
    exact Tidepool.reset q _ h
  exact Tidepool.resetAfter q h r

theorem East.runEq (q : East u x y) (n : Nat) :
    East (u+n) (run x n) (run y n) := by
  induction n with
  | zero => exact q
  | succ n ih =>
    intro j h
    unfold boundary at h
    rw [run,run,Rule30.step,Rule30.step,
      show j+shift-1=j-1+shift by omega,show j+shift+1=j+1+shift by omega,
      ih _ (by unfold boundary;omega),ih _ (by unfold boundary;omega),ih _ (by unfold boundary;omega)]

theorem East.edited (q : East u x y) (d : Nat) (a : Int) (v : Bool) :
    East (u+d) (touch x d a v) (touch y d (a+shift) v) := by
  cases v
  · exact q.runEq d
  intro j h
  rw [touch,touch,if_pos rfl,if_pos rfl,veto,veto,(q.runEq d) j h]
  simp only [Int.add_left_inj]

theorem coupled (z : Row) : Coupled z 0 (Tidepool.input z) (Tidepool.install date z) :=
  ⟨fun j h => Tidepool.preserved z opening 0 j (by unfold boundary at h;omega),fun _ _ => rfl⟩

namespace Coupled

theorem flow (q : Coupled z u x y) (p : Pool x) (r : u%11=0) (l : u+n≤date) :
    Coupled z (u+n) (run x n) (run y n) := by
  induction n with
  | zero => exact q
  | succ n ih =>
    have f := ih (by omega)
    have e : Tidepool.Opens (date-u) := by
      have g := opening
      unfold Tidepool.Opens at *
      omega
    have h (j : Int) (d : j≤boundary (u+n)+1) :
        run y n (j+shift)=run (Tidepool.install date z) (u+n) (j+shift) := by
      by_cases c : j<boundary (u+n)
      · exact f.lower j c
      have v := Tidepool.past p (Tidepool.reset (Tidepool.pool z) u r) e n
        (by omega) j (by unfold boundary at d;omega)
      rw [←run_add] at v
      rw [f.upper j (by omega),v]
      exact (Tidepool.preserved z opening _ j (by unfold boundary at c;omega)).symm
    refine ⟨q.upper.runEq _,?_⟩
    intro j a
    unfold boundary at a
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      show j+shift-1=j-1+shift by omega,show j+shift+1=j+1+shift by omega,
      h _ (by unfold boundary;omega),h _ (by unfold boundary;omega),h _ (by unfold boundary;omega)]

theorem intervene (q : Coupled z u x y) (p : Pool x) (r : u%11=0)
    (l : u+(d+k)≤date) (j : 8+↑k≤a) (v : Bool) :
    Coupled z (u+(d+k)) (run (touch x d a v) k) (run (touch y d (a+shift) v) k) := by
  refine ⟨?_,?_⟩
  · rw [←Nat.add_assoc]
    exact (q.upper.edited d a v).runEq k
  intro i h
  rw [untouched y _ _ _ _ (by unfold boundary at h;omega)]
  exact (q.flow p r l).lower _ h

end Coupled

end Rule30.QueueVeto.Both
