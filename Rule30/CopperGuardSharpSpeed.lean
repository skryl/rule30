import Rule30.CopperGuardSharpVisit

/-! The same fixed pair can respond on the light-cone boundary
from the farthest gate if the initial visit is high. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

open GuardFar (Test Watches Quiet)
variable {x : Row} {t n k : Nat} {i a : Int}

def fast (i : Int) (n : Nat) : Test := fun x t =>
  n+7≤t ∧ confirm n (record x i (t-(n+7)))=true

theorem onlyPair (i : Int) (w : 4≤n) : Watches (i-1) (fast i n) := by
  rintro x t ⟨l,p⟩ y g
  refine ⟨l,?_⟩
  rw [←p]
  apply finite w
  intro k u
  unfold record
  rw [g _ (by omega) _ (by omega),g _ (by omega) _ (by omega)]

theorem acquired (h : Ready x a) (e : FirstLow x a (k+1)) (l : i-↑n≤a) (w : a+3≤i) :
    confirm n (record x i (11*k))=true := by
  have g : Quiet x a (11*k) := ⟨h,fun j b => e.2 j (by omega)⟩
  apply (visit g l w).mpr
  rw [show 11*k/11=k by omega]
  exact ⟨by omega,e.1⟩

theorem prompt (h : Ready x a) (e : FirstLow x a (k+1)) (l : i-↑n≤a) (w : a+3≤i)
    (p : 4≤n) :
    let u := 11*(k+1)+(n-4)
    fast i n x u ∧ ∀t<u,¬fast i n x t := by
  intro u
  have y : u=11*k+(n+7) := by unfold u;omega
  constructor
  · refine ⟨by omega,?_⟩
    rw [y,Nat.add_sub_cancel]
    exact acquired h e l w
  rintro t b ⟨_,z⟩
  have g : Quiet x a (t-(n+7)) := ⟨h,fun j f => e.2 j (by omega)⟩
  obtain ⟨_,v⟩ := (visit g l w).mp z
  exact e.2 _ (by omega) v

theorem silent (h : Ready x a) (g : ∀j,¬Low x a j) (l : i-↑n≤a) (w : a+3≤i) :
    ¬fast i n x t := by
  rintro ⟨_,e⟩
  exact g _ ((visit (t:=t-(n+7)) ⟨h,fun j _ => g j⟩ l w).mp e).2

end Rule30.Copper.GuardSharp
