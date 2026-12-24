import Rule30.CouplerStripeDuplexAction

/-! The unbounded carrier has no endpoint. If neither lane ever
supplies a mark the raw moving signal stays low forever after
initialization. The detector needs no deadline. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {p : Code}

private theorem emptyWire (h : ∀j,p j=(false,false)) : wire p=base := by
  funext i
  unfold wire
  dsimp only
  split
  · rfl
  have z : base i=carrier (i-11) := by rw [base,if_neg (by omega),if_neg (by omega)]
  rw [h,z,carrier]
  split
  · simp <;> omega
  split
  · simp <;> omega
  rfl

theorem silent (h : ∀j,p j=(false,false)) (t : Nat) (l : 6≤t) :
    signal (wire p) t=false := by
  let q : Code := fun j => if j=t+1 then (true,false) else (false,false)
  have a : First q (t+1) := by
    refine ⟨by omega,fun j u => if_neg (by omega),?_⟩
    simp [Active,q]
  have z := a.open.report.2.2 t l (by unfold date;omega)
  rw [signal,a.ahead.after _ _ (by unfold origin;omega)] at z
  rw [emptyWire h]
  exact z

private theorem first (a : p 0=(false,false)) {n : Nat} (h : Active (p n)) :
    ∃k,First p k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃j,j<n ∧ Active (p j)
    · obtain ⟨j,l,g⟩ := e
      exact ih j l g
    refine ⟨n,?_,?_,h⟩
    · cases n with
      | zero => exact False.elim (h a)
      | succ n => omega
    intro j l
    exact Classical.byContradiction (fun u => e ⟨j,l,u⟩)

/-- The first delivery is decoded from one raw bit per tick. -/
theorem exact (a : p 0=(false,false)) (s : Bits) :
    (∃t,Report (wire p) t ∧ read (wire p) t=s) ↔ ∃k,First p k ∧ p k=s := by
  constructor
  · rintro ⟨t,r,g⟩
    by_cases e : ∃n,Active (p n)
    · obtain ⟨n,u⟩ := e
      obtain ⟨k,m⟩ := first a u
      rw [r.unique m.open.report,m.open.decode] at g
      exact ⟨k,m,g⟩
    have h (j : Nat) : p j=(false,false) :=
      Classical.byContradiction (fun u => e ⟨j,u⟩)
    exact False.elim (Bool.false_ne_true ((silent h t r.1).symm.trans r.2.1))
  rintro ⟨k,h,rfl⟩
  exact ⟨date k,h.open.report,h.open.decode⟩

end Rule30.WriteChain.Duplex
