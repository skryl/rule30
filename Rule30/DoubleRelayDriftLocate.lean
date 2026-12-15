import Rule30.DoubleRelayDriftBar

/-!
The first threshold still ahead of the growing stripe gives the
passage number. Thresholds come from one fixed reference trajectory,
independent of both inputs and the time of the switch.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift

def passed (x : Row) (q : Nat) :=
  decide (∀ i : Fin (cut q+1), x (point i.val)=Balance.ink (point i.val))

def locate (x : Row) (k : Nat) := Odometer.first (fun q => !passed x q) k

variable {x : Row} {q r k : Nat}

theorem Flow.same (h : Flow x r q) (p : Nat) (a : p≤2) (j : Int) (b : j≤17+span q) :
    run x p j=run Balance.basis (span q+p) j := by
  rw [run_add Balance.basis]
  apply light_cone
  intro z _ hi
  exact h.west _ (by unfold site Split.line;omega)

theorem Flow.past (h : Flow x r q) (p : Nat) (a : p≤2) (n : Nat) (lt : n<q) :
    passed (run x p) n=true := by
  apply decide_eq_true
  intro i
  obtain ⟨e,f,_⟩ := threshold n
  have le : i.val≤cut n := by omega
  rw [h.same p a _ (by unfold point span at *;omega)]
  exact grows (span n+12) (span q+p) (point (cut n)) (by unfold span;omega) f _
    (by unfold point;omega)

theorem Flow.present (h : Flow x r q) (p : Nat) (a : p≤2) :
    passed (run x p) q=false := by
  apply decide_eq_false
  intro g
  obtain ⟨e,_,f⟩ := threshold q
  have v : ∀ j<point (cut q), run Balance.basis (span q+p) j=Balance.ink j := by
    intro j hj
    by_cases w : j< -35
    · exact Drift.west _ _ w
    rw [←h.same p a _ (by unfold point at hj;omega)]
    let i : Fin (cut q+1) := ⟨(j+35).toNat,by unfold point at hj;omega⟩
    have b := g i
    rwa [show point i.val=j by unfold point;simp only [i];omega] at b
  exact f (grows (span q+p) (span q+12) _ (by omega) v _ (by omega))

theorem Flow.locate (h : Flow x r q) (p : Nat) (a : p≤2) (ok : q≤k) :
    Drift.locate (run x p) k=q := by
  let f := fun n => !passed (run x p) n
  obtain ⟨_,b,c⟩ := Odometer.first_spec f k
  change f (Drift.locate (run x p) k)=false → Drift.locate (run x p) k=k at c
  by_cases lt : Drift.locate (run x p) k<q
  · have e := c (by rw [show f _=false from by dsimp [f];rw [h.past _ a _ lt];rfl])
    omega
  by_cases gt : q<Drift.locate (run x p) k
  · have e : f q=false := b q gt
    dsimp [f] at e
    rw [h.present _ a] at e
    contradiction
  omega

theorem Flow.indicator (h : Flow x r q) (p : Nat) (a : p≤2) :
    run x p (-36)=true := by
  rw [h.same _ a _ (by omega),Drift.west _ _ (by decide)]
  rfl

theorem before {y : Nat} (h : Split.Ready x r (y+1)) (p : Nat) (a : p≤1) :
    run x p (-36)=false :=
  (h.front p (by omega)).2 _ (by omega) (by unfold Split.line;omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
