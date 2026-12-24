import Rule30.CouplerStripeSelectBankVoteBounceLaunch
import Rule30.RingChoiceBox

/-! An arbitrary finite-state observer at the eastern clock
can inspect any fixed suffix, even the entire half-line to its east.
It cannot emit exactly the chosen flags, even eventually. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

open RingChoice.Box (Bound)

def Local {α : Type} (x : Row) (r : Nat) (q : Nat → α) (out : Nat → Prop) :=
  ∀s t : Nat,q s=q t → Shared (-4-↑r) (right x s) (right x t) →
    q (s+1)=q (t+1) ∧ (out s ↔ out t)

variable {x : Row} {r s t : Nat} {α : Type} {q : Nat → α} {out : Nat → Prop}

theorem same (h : Local x r q out) (f : q s=q t)
    (g : Shared (-4-↑r) (right x s) (right x t)) (d : Nat) :
    out (s+d) ↔ out (t+d) := by
  have p (n : Nat) : Shared (-4-↑r) (right x (s+n)) (right x (t+n)) := by
    rw [Switch.Register.add,Switch.Register.add]
    exact g.after n
  have e : q (s+d)=q (t+d) := by
    induction d with
    | zero => exact f
    | succ d ih => exact (h _ _ ih (p d)).1
  exact (h _ _ e (p d)).2

theorem periodic (h : Pivot.Enabled x) (m : Nat) (l : r≤m) :
    Shared (-4-↑r) (right x (Rise.pulse m)) x := by
  have z : Switch.Register.Cycle x (-4) 8192 := by
    intro i p
    exact (h.state.fixed.after 8192 i (by omega)).trans
      ((Depth.resets true i p).trans (h.state.fixed i (by omega)).symm)
  exact fun i p => z.extend (m+4) i (by omega)

theorem grows (m : Nat) : m<Rise.pulse m := by
  induction m with
  | zero => exact Track.positive _
  | succ m ih => rw [Rise.twice];omega

theorem limit (h : Pivot.Enabled x) (b : Bound α)
    (f : Local x r q out) (startAt : Nat)
    (good : ∀n : Nat,startAt≤n → (out n ↔ Emit x n)) : False := by
  obtain ⟨i,j,l,_,e⟩ := b.collide (fun k => q (Rise.pulse (r+startAt+k)))
  let m := r+startAt+i
  let n := r+startAt+j
  have p : m+1≤n := by unfold m n;omega
  have a := increasing p
  rw [Rise.twice] at a
  have u := grows m
  have w : startAt≤m := by unfold m;omega
  have v : Shared (-4-↑r) (right x (Rise.pulse m)) (right x (Rise.pulse n)) :=
    fun k g => (periodic h m (by unfold m;omega) k g).trans
      (periodic h n (by unfold n;omega) k g).symm
  have z := same f e v (Rise.pulse m)
  change out (Rise.pulse m+Rise.pulse m) ↔ out (Rise.pulse n+Rise.pulse m) at z
  rw [good _ (by omega),good _ (by omega)] at z
  have y := z.mp ((exactLaunch h _).mpr ⟨m+1,(Rise.twice m).symm⟩)
  have := doubled h ((exactLaunch h _).mpr ⟨n,rfl⟩) y (by omega)
  omega

end Rule30.WriteChain.Select.Bank.Vote.Bounce
