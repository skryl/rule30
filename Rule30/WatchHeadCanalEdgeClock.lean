import Rule30.WatchHeadCanalEdgeAlarm

/-! A period-two raw header shared by the two launch choices.
The negative trajectory is exact for all ticks, even before
the rightmost one reaches the vicinity of the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge.Address
open Fast (Clock Top)
open Latch (translate)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

variable (a : Address) (u : Nat) (b : Bool)

def bottom (u : Nat) := ↑a.shift+base a.phase (2*u)
def first (u : Nat) := ↑a.shift+root a.phase (2*u)
def field (u : Nat) := a.first u+↑(a.phase%2)

theorem bounds :
    a.bottom u< -↑(2*u:Nat) ∧ -↑(2*u:Nat)<a.first u ∧
    a.first u≤a.field u := by
  have h : a.shift≤79 := (range a.index).2
  unfold bottom base field first root
  omega

theorem bottomRow : Lower (a.row (2*u) b) (a.bottom u) 0 := by
  intro i
  have g := a.bounds u
  have f : a.row (2*u) b (a.bottom u-↑i)=a.anchor (2*u) (a.bottom u-↑i) := by
    cases b
    · rfl
    rw [row,if_pos rfl,flip,trial,if_neg (by omega)]
  rw [f,anchor,translate,show a.bottom u-↑i-↑a.shift=base a.phase (2*u)-↑i by
    unfold bottom;omega,left]

theorem top : Top (a.row (2*u) b) (a.first u) (crown a.phase) := by
  intro i
  have g := a.bounds u
  have f : a.row (2*u) b (a.first u+↑i)=a.anchor (2*u) (a.first u+↑i) := by
    cases b
    · rfl
    rw [row,if_pos rfl,flip,trial,if_neg (by omega)]
  rw [f,anchor,translate,show a.first u+↑i-↑a.shift=root a.phase (2*u)+↑i by
    unfold first;omega]
  exact crest a.phase (2*u) (by omega) i

def sender (a : Address) (u : Nat) (b : Bool) (age : Nat) : Clock where
  x := a.row (2*u) b
  d := a.field u
  P := 2
  E := age
  B := fun j => witness (a.bottom u) (a.field u) (2^(1+j))
  H := by
    intro i hi
    have q := a.bounds u
    exact Fast.Top.returns (k:=0) (a.top u b)
      (by change Ray.walk (crown a.phase) 2>>>0=_;unfold crown;split <;> decide) i (by omega)
  L := by
    intro j
    have h := (a.bottomRow u b).changed (a.field u) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded (age : Nat) : (a.sender u b age).Loaded Age.Writes.prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw Age.Writes.prog).length =>
      (Ray.walk (crown a.phase) 1).testBit (a.phase%2+1+i.val))=Fast.raw Age.Writes.prog := by
    unfold crown
    by_cases e : a.phase%2=0
    · rw [e];decide +kernel
    rw [show a.phase%2=1 by omega];decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  congr 1
  funext i
  rw [←(a.top u b).run 1 (a.phase%2+1+i.val)]
  change frame (a.row (2*u) b) 1 (a.field u+1+↑i.val)=_
  congr 1
  unfold field;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge.Address
