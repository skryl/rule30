import Rule30.CouplerStripeSelectBankVoteBounceEdge

/-! A distributed passive observer propagating at most
one cell east per tick also fails at this clock. The right-moving
cone sees a finite prefix followed by a periodic state tail. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

open RingChoice.Box (Bound)

/-- Observer site i at time t is at physical position t+i.
    Its next state may use every observer state at offsets i and above,
    and a fixed distance to the west of i for the raw Rule 30 taps.
    The transition may be site dependent in a finite initial strip. -/
structure Cone {α : Type} (x : Row) (r n p : Nat) (q : Nat → Nat → α)
    (out : Nat → Prop) : Prop where
  width : 36+r≤n
  period : 0<p
  seed : ∀i : Nat,n≤i → q 0 (i+p)=q 0 i
  advance : ∀s t i k : Nat,(i=k ∨ (n≤i ∧ n≤k)) →
    (∀j : Nat,q s (i+j)=q t (k+j)) →
    (∀j : Int,-4-↑r≤j → right x s (↑i+j)=right x t (↑k+j)) →
    q (s+1) i=q (t+1) k
  read : ∀s t : Nat,(∀i : Nat,q s i=q t i) →
    Shared (-4-↑r) (right x s) (right x t) → (out s ↔ out t)

variable {x : Row} {r n p : Nat} {α : Type} {q : Nat → Nat → α} {out : Nat → Prop}

theorem tail (h : Pivot.Enabled x) (c : Cone x r n p q out) (t i : Nat) (l : n≤i) :
    q t (i+p)=q t i := by
  induction t generalizing i with
  | zero => exact c.seed _ l
  | succ t ih =>
    refine c.advance _ _ _ _ (.inr ⟨by omega,l⟩) ?_ ?_
    · intro j
      rw [show i+p+j=i+j+p by omega]
      exact ih _ (by omega)
    intro j b
    have := c.width
    rw [h.state.fixed.after t _ (by omega),h.state.fixed.after t _ (by omega),
      Flow.rightBorder _ _ _ (by omega),Flow.rightBorder _ _ _ (by omega)]

def window {β : Type} (w : Nat) (v : Nat → Nat → β) (t : Nat) (i : Fin w) := v t i.val

theorem recover (h : Pivot.Enabled x) (c : Cone x r n p q out)
    {s t : Nat} (f : window (n+p) q s=window (n+p) q t) (i : Nat) : q s i=q t i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases y : i<n+p
    · exact congrFun f ⟨i,y⟩
    have := c.period
    have a : n≤i-p := by omega
    have u := (tail h c s _ a).trans ((ih (i-p) (by omega)).trans (tail h c t _ a).symm)
    rwa [Nat.sub_add_cancel (by omega)] at u

theorem compressed (h : Pivot.Enabled x) (c : Cone x r n p q out) :
    Local x r (window (n+p) q) out := by
  intro s t f g
  have v := recover h c f
  refine ⟨?_,c.read s t v g⟩
  funext i
  exact c.advance s t i.val i.val (.inl rfl) (fun _ => v _) (fun _ l => g _ (by omega))

theorem speed (h : Pivot.Enabled x) (b : Bound α) (c : Cone x r n p q out)
    (startAt : Nat) (good : ∀t : Nat,startAt≤t → (out t ↔ Emit x t)) : False :=
  limit h (b.vector _) (compressed h c) startAt good

end Rule30.WriteChain.Select.Bank.Vote.Bounce
