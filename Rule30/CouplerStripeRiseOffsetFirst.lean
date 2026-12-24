import Rule30.CouplerStripeSelectBankVoteRiseResult

/-! On any two trajectories with a common right tail, the first
difference stays on its original right-moving ray. This gives a
three-way comparison of the nearest markers on the two trajectories. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Diff (x y : Row) (r : Int) : Prop where
  east : Shared (r+1) x y
  bit : x r≠y r

structure First (x : Row) (r : Int) : Prop where
  neg : r<0
  bit : x r=true
  clear : ∀i : Int,r<i → i<0 → x i=false

variable {x y : Row} {r i j : Int} {k : Nat} {a : Bool}

theorem Diff.later (h : Diff x y r) (t : Nat) : Diff (right x t) (right y t) r := by
  refine ⟨h.east.after t,?_⟩
  have f := Switch.Register.flip h.east t
  exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → c≠d → a≠b by decide) _ _ _ _ f h.bit

theorem differ (h : Shared r x y) (p : x≠y) :
    ∃i : Int,i<r ∧ Diff x y i := by
  have e : ∃i : Int,x i≠y i := by
    by_cases f : ∃i : Int,x i≠y i
    · exact f
    exact False.elim (p (funext fun i => Classical.byContradiction (fun u => f ⟨i,u⟩)))
  obtain ⟨i,b⟩ := e
  have g : ∀n : Nat,x (r-↑n)≠y (r-↑n) → ∃j : Int,j<r ∧ Diff x y j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v
      by_cases u : ∃m : Nat,m<n ∧ x (r-↑m)≠y (r-↑m)
      · obtain ⟨m,l,c⟩ := u
        exact ih m l c
      refine ⟨r-↑n,?_,⟨?_,v⟩⟩
      · by_cases l : r≤r-↑n
        · exact False.elim (v (h _ l))
        omega
      intro j q
      by_cases l : r≤j
      · exact h _ l
      apply Classical.byContradiction
      intro z
      exact u ⟨(r-j).toNat,by omega,by rwa [show r-↑(r-j).toNat=j by omega]⟩
  have l : i<r := by
    by_cases q : r≤i
    · exact False.elim (b (h i q))
    omega
  exact g (r-i).toNat (by rwa [show r-↑(r-i).toNat=i by omega])

theorem fromGap (h : Depth.Gap x k a) : First x (spot k a) :=
  ⟨by have := h.size;have := Depth.nearSpot k a;omega,h.mark,h.clear⟩

theorem First.unique (p : First x i) (q : First x j) : i=j := by
  by_cases e : i<j
  · have := p.clear _ e q.neg
    rw [q.bit] at this
    contradiction
  by_cases e' : j<i
  · have := q.clear _ e' p.neg
    rw [p.bit] at this
    contradiction
  omega

theorem Diff.controls (d : Diff x y r) (l : r<0) (p : First x i) (q : First y j) :
    (r<j → i=j) ∧ (j<r → i=r) ∧ (j=r → i<r) := by
  constructor
  · intro g
    exact p.unique ⟨q.neg,(d.east j (by omega)).trans q.bit,fun k u v =>
      (d.east k (by omega)).trans (q.clear k u v)⟩
  constructor
  · intro g
    refine p.unique ⟨l,?_,fun k u v =>
      (d.east k (by omega)).trans (q.clear k (by omega) v)⟩
    have f := d.bit
    rw [q.clear r g l] at f
    exact (show ∀a : Bool,a≠false → a=true by decide) _ f
  intro g
  by_cases e : r<i
  · have := (d.east i (by omega)).trans (q.clear i (by omega) p.neg)
    rw [p.bit] at this
    contradiction
  by_cases f : i=r
  · have b := d.bit
    rw [f] at p
    rw [g] at q
    exact False.elim (b (p.bit.trans q.bit.symm))
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
