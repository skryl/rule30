import Rule30.CouplerStripeQuartetPath
import Rule30.CouplerStripeQuartetCert0
import Rule30.CouplerStripeQuartetCert1
import Rule30.CouplerStripeQuartetCert2
import Rule30.CouplerStripeQuartetCert3

/-! The same destination is read twice, half a period apart.
A path avoiding a command cannot put its later first state in its
own earlier second slot after a displacement of two or four mod six. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem verified (p : Op) : ∃g : Table,g.Valid p := by
  rcases show p=0 ∨ p=1 ∨ p=2 ∨ p=3 by decide +revert with e|e|e|e
  · exact ⟨cert0,e.symm ▸ valid0⟩
  · exact ⟨cert1,e.symm ▸ valid1⟩
  · exact ⟨cert2,e.symm ▸ valid2⟩
  exact ⟨cert3,e.symm ▸ valid3⟩

theorem hit {f : Nat → State} {P : Nat} (z : P%6=2 ∨ P%6=4)
    (e : Path f) (a : (f (9+P)).1=(f 9).2) (p : Op) :
    ∃t,t≤P+17 ∧ ¬missing p (f t) := by
  obtain ⟨g,h⟩ := verified p
  apply Classical.byContradiction
  intro bad
  have m (t : Nat) (l : t≤P+17) : missing p (f t) :=
    Classical.byContradiction fun u => bad ⟨t,l,u⟩
  have c (j : Nat) (l : j≤P) : g.core (f (9+j)) := by
    constructor
    · rw [Nat.add_comm]
      exact h.left e 9 (by decide) (fun i u => m _ (by omega))
    exact h.right e 9 (by decide) (fun i u => m _ (by omega))
  have k := h.walk (a:=9) e P c
  have r := (h.edge (f 9) false).2.2 (c 0 (by omega))
  rw [a] at k
  rcases z with w|w
  · rw [w,r.2.1] at k;contradiction
  rw [w,r.2.2.1] at k;contradiction

theorem cover {w : Nat → Cell} {q : Nat → Bool} {P : Nat}
    (a : ∀t,w (t+1)=move (w t) (q t))
    (b : ∀t,q (t+P)=(!q t)) (z : P%6=2 ∨ P%6=4) (p : Op) :
    ∃t,t≤2*P+17 ∧ command (w t)=p := by
  let f : Nat → State := fun t => (w t,w (t+P))
  have e : Path f := by
    intro t
    refine ⟨q t,?_⟩
    simp only [f,nextPair,show t+1+P=t+P+1 by omega,a,b,Bool.not_not]
  obtain ⟨t,l,h⟩ := hit z e rfl p
  by_cases u : command (w t)=p
  · exact ⟨t,by omega,u⟩
  exact ⟨t+P,by omega,Classical.byContradiction fun v => h ⟨u,v⟩⟩

end Rule30.WriteChain.Quartet
