import Rule30.ForwardChainInputs

/-!
Diagnostic rewrites on a live sweep. The evolution from the edited
row agrees throughout the observed prefix, at every subsequent tick,
with an ordinary run containing the new data from the beginning.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan

def rewriteAt (p : Program) (s : Bool) (n i : Nat) (d : Cell) :=
  load (frame p s n i) (base p i) d

variable (p : Program) (s : Bool) (i : Nat) (d : Cell) {n m : Nat}

theorem changed_frame (j : Nat) (a : j<width p n i) :
    rewriteAt p s n i d j=frame (change p i d) s n i j := by
  rw [rewriteAt,load,read_at p _ _ _ _ a,read_at _ _ _ _ _ (by rw [width,size_same];exact a),
    installed,load]

theorem changed_evolution (t j : Nat) (a : j<width p n i) :
    atTime (rewriteAt p s n i d) t j=
      atTime (seed (change p i d) s) (stamp p n i+t) j := by
  rw [← following,← date_same p i d n i,run_eq,run_eq]
  exact local_steps _ _ (fun k _ _ => changed_frame _ _ _ _ _ (by omega))

theorem changed_later (b : n≤m) (k j : Nat) (a : j<width p n i) :
    atTime (rewriteAt p s n i d) (stamp p m (i+k)-stamp p n i) j=
      frame (change p i d) s m (i+k) j := by
  rw [changed_evolution _ _ _ _ _ _ a,Nat.add_sub_of_le (future p b i k),
    frame,date_same]

theorem changed_decision (b : n≤m) (k : Nat) (a : i+k≤n+1) :
    let r := i+k
    let y := atTime (rewriteAt p s n i d) (stamp p m (r+4)-stamp p n i)
    y (base p r+4)=value (change p i d) s r ∧
      y (flag p r)=value (change p i d) s (r+1) := by
  let q := change p i d
  have z := swept q s (show i+k≤m+1 by omega)
  have h := fits p a i
  dsimp only
  rw [Nat.add_assoc i k 4,changed_later p s i d b _ _ (by omega),
    changed_later p s i d b _ _ (by unfold flag;omega),← Nat.add_assoc i k 4,flag,
    ← size_same p i d (i+k)]
  exact ⟨z.selector,z.answer⟩

end Rule30.Twin.Dual.Chain
