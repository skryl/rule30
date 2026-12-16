import Rule30.CopperGuardSharpVeto

/-! At the farthest gate, the decisive sample is the first
sample that any intervention on the low can change. -/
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

open GuardFar (Quiet)
variable {x : Row} {n k d : Nat} {i a : Int}

theorem disabled (h : Ready x a) (e : FirstLow x a (k+1))
    (q : i=a+↑d) (l : 4≤d) (m : d≤n) (w : n≤d+3) :
    confirm n (trial x a i k)=false := by
  apply Bool.eq_false_iff.mpr
  rw [confirm,ne_eq,decide_eq_true_eq]
  intro f
  obtain ⟨b,z⟩ := Classical.not_forall.mp f
  obtain ⟨u,y,g⟩ := Classical.not_not.mp z
  have p : lock (record x i (11*k)) n b.val :=
    (stable (n:=n) (fun j c => preceding e q j (by omega))).mpr y
  have r : Quiet x a (11*k) := ⟨h,fun j c => e.2 j (by omega)⟩
  have v := ((position r (by omega) u (by omega)).mp p).2
  rw [show b.val=d by omega,vetoHigh a i x k q l] at g
  contradiction

theorem boundary (h : Ready x a) (e : FirstLow x a (k+1))
    (q : i=a+↑n) (l : 4≤n) :
    let s := record x i (11*k)
    let z := trial x a i k
    confirm n s=true ∧ confirm n z=false ∧
      (∀j<n+7,s j=z j) ∧ (s (n+7)).1≠(z (n+7)).1 := by
  exact ⟨acquired h e (by omega) (by omega),disabled h e q l (by omega) (by omega),
    preceding e q,last e q l⟩

theorem tooSoon (e : FirstLow x a (k+1)) (q : i=a+↑n) (w : d<n+7)
    (f : Tape → Bool) (visible : ∀r z, (∀j≤d,r j=z j) → f r=f z) :
    f (record x i (11*k))=f (trial x a i k) :=
  visible _ _ (fun j g => preceding e q j (by omega))

end Rule30.Copper.GuardSharp
