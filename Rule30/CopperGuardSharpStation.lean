import Rule30.CopperGuardSharpSnapshot

/-! Read the same two sites at every tick. Completion time
is the low time plus exactly n+3. -/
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

open GuardFar (Test Watches)
variable {x : Row} {t n k : Nat} {i s a : Int}

def FixedDelay (f : Test) (i : Int) (n d : Nat) :=
  ∀x a,Ready x a → i-↑n≤a → a+3≤i →
    (∀k,FirstLow x a k → f x (11*k+d)) ∧
    (∀t,f x t → ∃k,11*k+d≤t ∧ Low x a k)

def detector (i : Int) (n : Nat) : Test := fun x t =>
  n+3≤t ∧ inspect n (record x i (t-(n+3)))=true

theorem pair (i : Int) (n : Nat) : Watches (i-1) (detector i n) := by
  rintro x t ⟨l,p⟩ y g
  refine ⟨l,?_⟩
  rw [←p]
  apply latest
  intro k w
  unfold record
  rw [g _ (by omega) _ (by omega),g _ (by omega) _ (by omega)]

theorem meets (i : Int) (n : Nat) : FixedDelay (detector i n) i n (n+3) := by
  intro x a h l w
  constructor
  · intro k e
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_cancel]
    exact (first h e l w).1
  rintro t ⟨y,r⟩
  apply Classical.byContradiction
  intro u
  exact quiet h l (t:=t-(n+3)) (fun j g z => u ⟨j,by omega,z⟩) (snapshot.mp r)

theorem firstReport (h : Ready x a) (e : FirstLow x a k) (l : i-↑n≤a) (w : a+3≤i) :
    detector i n x (11*k+(n+3)) ∧ ∀t<11*k+(n+3),¬detector i n x t := by
  obtain ⟨p,g⟩ := meets i n x a h l w
  refine ⟨p k e,?_⟩
  intro t b r
  obtain ⟨j,v,z⟩ := g t r
  exact e.2 j (by omega) z

end Rule30.Copper.GuardSharp
