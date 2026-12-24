import Rule30.CouplerStripeRiseOffsetFirst

/-! Every positive multiple of 131072 is a physical far scan.
The same local hypotheses are restored at each such tick, including
the existence of a leftmost high on a finite input. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def tick (n : Nat) := 131072*n

def Visit (x : Row) (s : Nat) (i : Int) :=
  ∃k a,8≤k ∧ Flow.Link x s k true a ∧ spot k a=i

variable {x : Row} {i j : Int} {m n k : Nat} {a : Bool}

theorem Visit.first (h : Visit x n i) : First (right x n) i := by
  obtain ⟨_,_,_,p,rfl⟩ := h
  exact fromGap p.scan.address

theorem Visit.unique (h : Visit x n i) (f : Visit x n j) : i=j :=
  h.first.unique f.first

theorem visit (h : Pivot.Enabled x) (l : 0<n) : ∃i,Visit x (tick n) i := by
  obtain ⟨k,a,b,r⟩ := (Pivot.alternate h (n-1)).far
  rw [show Pivot.ask (2*(n-1)+1)=tick n by unfold Pivot.ask tick;omega] at r
  exact ⟨_,k,a,b,r,rfl⟩

theorem observed (h : Pivot.Enabled x) (l : 0<n) (p : First (right x (tick n)) i) :
    Visit x (tick n) i := by
  obtain ⟨j,b⟩ := visit h l
  rwa [p.unique b.first]

theorem fixed (h : Pivot.Enabled x) : Shared (-14) x (Depth.base true) := by
  intro i l
  by_cases e : -11≤i
  · exact h.state.fixed _ e
  rw [Depth.origin _ _ (by omega)]
  rcases (show i= -12 ∨ i= -13 ∨ i= -14 by omega) with rfl|rfl|rfl
  · exact h.state.phase
  · exact h.state.payload
  exact h.adj

theorem seedCycle : Cycle (Depth.base true) (-14) 131072 := by
  obtain ⟨k,a,l,g⟩ := existsAt 0
  have v := Depth.prefixCycle g
  have b := Depth.nearSpot k a
  intro i u
  exact v _ (by omega)

theorem clock (h : Pivot.Enabled x) (n : Nat) : Cycle x (-14) (tick n) := by
  intro i e
  exact ((fixed h).after (tick n) i e).trans
    (((seedCycle.times n) i e).trans ((fixed h) i e).symm)

theorem western (h : Flow.Edge x i) (t : Nat) : Flow.Edge (right x t) (i-2*↑t) := by
  have v := Flow.edge h t
  refine ⟨?_,?_⟩
  · rw [right,show i-2*↑t+↑t=i-↑t by omega]
    exact v.1
  intro j l
  rw [right]
  exact v.2 _ (by omega)

theorem shifted (h : Pivot.Enabled x) (n : Nat) : Pivot.Enabled (right x (tick n)) := by
  obtain ⟨i,e⟩ := h.edge
  have r := clock h n
  exact ⟨⟨fun j l => (r j (by omega)).trans (h.state.fixed j l),
    (r _ (by decide)).trans h.state.phase,(r _ (by decide)).trans h.state.payload⟩,
    (r _ (by decide)).trans h.adj,_,western e _⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
