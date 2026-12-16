import Rule30.PentaTollEyeLatchDecision

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Routing.Op (LeftEq)
open Rule30.Diagonal.Packets.Spatial (cone)
set_option maxRecDepth 5000
variable {x y : Row} {q b : Bool}

open Chart (Pair)

def experiment (q b : Bool) := connect (supply decision 0) q b

/-- Check a fixed window twice. The second check is always after startup. -/
def double (x : Row) (t : Nat) :=
  plate.fires (run x t) ∧ plate.fires (run x (139074+t))

theorem late (x : Row) (n : Nat) (p : Pair)
    (h : Ready (run x n) decision 0 (address p.1 p.2)) (l : n≤139074) :
    ((∃t,double x t) ↔ p.1=true) ∧ ((∀m,∃t,m≤t ∧ double x t) ↔ p.1=true) := by
  have early : (∃t,double x t) → p.1=true := by
    rintro ⟨t,_,a⟩
    rw [show 139074+t=n+(139074+t-n) by omega,run_add,opens p h] at a
    exact a.choose_spec.2
  have hit : p.1=true → ∀m,∃t,m≤t ∧ double x t := by
    intro a m
    refine ⟨n+anchor m,?_,?_,?_⟩
    · unfold anchor period; omega
    · rw [run_add,opens p h]
      exact ⟨m,rfl,a⟩
    rw [show 139074+(n+anchor m)=n+anchor (m+2) by unfold anchor period;omega,
      run_add,opens p h]
    exact ⟨m+2,rfl,a⟩
  have first : (∀m,∃t,m≤t ∧ double x t) → ∃t,double x t := by
    intro b
    obtain ⟨t,_,a⟩ := b 0
    exact ⟨t,a⟩
  exact ⟨⟨early,first ∘ hit⟩,⟨early ∘ first,hit⟩⟩

theorem unedited (q b : Bool) :
    ((∃t,double (experiment q b) t) ↔ (q ^^ b)=true) ∧
    ((∀m,∃t,m≤t ∧ double (experiment q b) t) ↔ (q ^^ b)=true) :=
  late _ 139074 (q ^^ b,q) (continueWith _ q b) (by decide)

end Rule30.Penta.Toll.EyeLatch
