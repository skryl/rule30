import Rule30.CopperGuardPauseFront

/-!
The input selects just one of finitely many canonical hold offsets.
A common sequence of block transitions for each such offset gives
the exact state at every sufficiently late block boundary, and says
whether acceptance occurred anywhere during that block.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

variable {m : Nat} (p : Program) (d : SensorBox m)
def advance (a : Nat) : Next m := fun k s => (effect p d a k s).1
def report (a k : Nat) (s : Fin m) := (effect p d a k s).2
def entry (w : Word) (r : Nat) : Entry m :=
  let k := begin p w r (2*m)
  ⟨k,runBox p d w (atBlock p w k)⟩

def visits (a : Nat) (x : Entry m) :=
  ∀n,∃k,n≤k ∧ report p d a k (states (advance p d a) x k)=true

variable {p d} {r k : Nat} {w : Word}

theorem aligned (q : Radius d r) (h : begin p w r (2*m)≤k) :
    states (advance p d (index (2*m) (shift p w))) (entry p d w r) k=
      runBox p d w (atBlock p w k) := by
  let a := advance p d (index (2*m) (shift p w))
  let x := entry p d w r
  have g : path (promote a) x k=some (runBox p d w (atBlock p w k)) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    induction n with
    | zero => exact GuardSuffix.prior _ _ _ (Nat.le_refl _)
    | succ n ih =>
      have u : begin p w r (2*m)≤begin p w r (2*m)+n := by omega
      rw [←Nat.add_assoc,GuardSuffix.later _ _ _ u,ih u]
      have b := (segmentEnd p d w (atBlock p w (begin p w r (2*m)+n))
          (width p (begin p w r (2*m)+n))).1
      rw [physical q u,next u] at b
      exact congrArg some b
  rwa [GuardRail.whole,Option.some.injEq] at g

theorem decision (q : Radius d r) (h : begin p w r (2*m)≤k) :
    report p d (index (2*m) (shift p w)) k
      (states (advance p d (index (2*m) (shift p w))) (entry p d w r) k)=true ↔
    ∃t,atBlock p w k≤t ∧ t<atBlock p w (k+1) ∧ d.yes (runBox p d w t)=true := by
  rw [aligned q h,report,←physical q h,(segmentEnd ..).2,next h]

theorem covers (q : Radius d r) (w : Word) (p : Program) :
    visits p d (index (2*m) (shift p w)) (entry p d w r) ↔
      Often d.yes (runBox p d w) := by
  constructor
  · intro a n
    obtain ⟨k,u,g⟩ := a (n+shift p w+begin p w r (2*m))
    have b : begin p w r (2*m)≤k := by omega
    obtain ⟨t,s,_,v⟩ := (decision q b).mp g
    have z := Rail.positive p k
    have := (lower b).2.1
    exact ⟨t,by omega,v⟩
  intro a n
  let j := n+begin p w r (2*m)
  have z := (lower (show begin p w r (2*m)≤j by unfold j;omega)).2.1
  obtain ⟨t,u,l⟩ := a (atBlock p w j)
  have b := GuardRail.covered p j (shift p w+t) (by omega)
  have y := Rail.bounded p (shift p w+t)
  have e : begin p w r (2*m)≤lag p (shift p w+t) := by unfold j at b;omega
  have b₁ := (lower e).2.1
  have b₂ := (lower (show begin p w r (2*m)≤lag p (shift p w+t)+1 by omega)).2.1
  refine ⟨_,by unfold j at b;omega,(decision q e).mpr ⟨t,?_,by omega,l⟩⟩
  have := y.1.resolve_left (by unfold begin at e;omega)
  omega

end Rule30.Copper.GuardPause
