import Rule30.CopperGuardPauseAlign

/-!
Two runs in the same pulse class which reach the same boundary
state at the same block index agree on all later block reports.
Finite advice can therefore label every such entry.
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

theorem shared (a : Nat) {x y : Entry m}
    (g : Meets (promote (advance p d a)) x y) (e : visits p d a x) : visits p d a y := by
  obtain ⟨t,h,l,z⟩ := g
  intro n
  obtain ⟨k,u,v⟩ := e (t+n)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t≤k by omega)
  have q := GuardSuffix.join _ _ _ h l z j
  rw [GuardRail.whole,GuardRail.whole,Option.some.injEq] at q
  exact ⟨_,show n≤t+j by omega,by rwa [←q]⟩

theorem consistent (a : Nat) :
    GuardRail.Invariant (promote (advance p d a)) (visits p d a) :=
  fun _ _ g => ⟨shared _ _ _ g,shared _ _ _ (GuardSuffix.symm _ _ _ g)⟩

abbrev Index (m : Nat) := Fin (2*m+cycle (2*m))
abbrev Answers (m : Nat) := Index m → List (Entry m) × List (Entry m)
def Sized (a : Answers m) := ∀u,(a u).1.length≤m ∧ (a u).2.length≤m

def solve (r : Nat) (a : Answers m) (w : Word) :=
  let i := label (2*m) (shift p w)
  GuardRail.test (promote (advance p d i.val)) (a i).1 (a i).2 (entry p d w r)

theorem reduction {r : Nat} (q : Radius d r) :
    ∃a : Answers m,Sized a ∧ ∀w,
      Solves (solve p d r a w) (Often d.yes (runBox p d w)) := by
  have g (i : Index m) : ∃z : List (Entry m) × List (Entry m),
      z.1.length≤m ∧ z.2.length≤m ∧ ∀x,
        Solves (GuardRail.test (promote (advance p d i.val)) z.1 z.2 x)
          (visits p d i.val x) := by
    obtain ⟨a,b,l,u,e⟩ := GuardRail.advice _ (GuardRail.total _) _ (consistent p d i.val)
    exact ⟨(a,b),l,u,e⟩
  let a : Answers m := fun i => Classical.choose (g i)
  have u (i : Index m) := Classical.choose_spec (g i)
  refine ⟨a,fun i => ⟨(u i).1,(u i).2.1⟩,?_⟩
  intro w
  rw [←covers q w p]
  exact (u (label (2*m) (shift p w))).2.2 (entry p d w r)

end Rule30.Copper.GuardPause
