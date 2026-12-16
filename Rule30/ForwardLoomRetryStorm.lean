import Rule30.ForwardLoomRetryWindows

/-! The first r occupied listening slots may all lose the high cell.
Their next copy reaches the oscillator. The same diagnostic leaves
the nonhalting run silent. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly.Home.Nine

def release (d n r : Nat) := second d n+gap d n*r
def faults (d n r : Nat) : Gate := fun k => wheel d n k && decide (k<release d n r)

theorem permitted (d n r : Nat) : Faults d (wheel d n) (faults d n r) := by
  intro k b
  have e := (Bool.and_eq_true_iff.mp b).1
  exact ⟨e,wheel.drain d n k e⟩

theorem ready (d n r : Nat) : wheel d n (release d n r)=true := by
  rw [release,(wheel.loop _ _).multiple,(wheel.next _ _).2.1]

theorem next (d n r : Nat) :
    Next (available (wheel d n) (faults d n r)) (halt d) (release d n r) := by
  refine ⟨by rw [release,waitLength];omega,by simp [available,faults,ready],fun k _ b => ?_⟩
  simp only [available,faults,decide_eq_true b,Bool.and_true]
  cases wheel d n k <;> rfl

variable {x : Row} {d n : Nat}

theorem Loaded.repeated (g : Loaded x d (wheel d n) .w) (r : Nat) :
    FirstTrial x (faults d n r) (stride*release d n r+952) :=
  g.retry (permitted _ _ _) (next _ _ _)

theorem Loaded.lost (g : Loaded x d (wheel d n) .w) {r j : Nat} (l : j<r) :
    let k := release d n j
    packet (prior x (faults d n r) k) ∧
    trial x (faults d n r) (stride*k) 5=false ∧
    (∀s,s≠5 → trial x (faults d n r) (stride*k) s=prior x (faults d n r) k s) ∧
    ¬detector.fires (trial x (faults d n r) (stride*k+952)) := by
  let k := release d n j
  have e := permitted d n r
  have a := g.cut e k
  have b : k<release d n r :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left l (wheel.loop d n).1) _
  have q : faults d n r k=true :=
    Bool.and_eq_true_iff.mpr ⟨ready d n j,decide_eq_true b⟩
  have w : packet (run x (stride*k)) := (g.every j).1.1
  have m := (g.attempts e k).mpr w
  have c := a.2.mpr ⟨q,w⟩
  rw [m.2.1] at c
  exact ⟨m,Bool.eq_false_iff.mpr c,a.1,(g.repeated r).2.2 _
    (by unfold stride;omega) |>.2⟩

theorem Loaded.arrives (g : Loaded x d (wheel d n) .w) (r : Nat) :
    packet (trial x (faults d n r) (stride*release d n r)) ∧
    detector.fires (trial x (faults d n r) (stride*release d n r+952)) := by
  refine ⟨?_,(g.repeated r).2.1⟩
  rw [atSlot,sentRow,erase,if_neg (by simp [faults])]
  exact (g.attempts (permitted _ _ _) _).mpr (g.every r).1.1

end Rule30.ForwardLoom.Retry
