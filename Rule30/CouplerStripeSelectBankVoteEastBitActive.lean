import Rule30.CouplerStripeSelectBankVoteEastBitFirst
import Rule30.CouplerStripeSelectBankVoteEastBitLoop

/-! Every cycle starts in the same protected state.
The raw launch word is present at the two working dates and
there are no intervening clock returns. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Active (x : Row) (b : Bool) (t : Nat) : Prop where
  initial : State x b
  now : State (right x t) b
  phase : t%32=0

variable {x : Row} {b : Bool} {t s : Nat}

theorem active (h : State x b) (n : Nat) : Active x b (before b n) := by
  refine ⟨h,state h n,?_⟩
  rw [before,Nat.mul_mod,show span b%32=0 by cases b <;> decide,Nat.zero_mul,Nat.zero_mod]

theorem sameClock (h : State x b) (s : Nat) :
    East.Clock x s ↔ East.Clock (row b) s := by
  constructor
  · rintro ⟨v,p,g⟩
    exact ⟨v,p,fun i l => (h.after s i (by omega)).symm.trans
      ((g i l).trans (h i (by omega)))⟩
  rintro ⟨v,p,g⟩
  exact ⟨v,p,fun i l => (h.after s i (by omega)).trans
    ((g i l).trans (h i (by omega)).symm)⟩

theorem clocks (h : State x b) (s : Nat) :
    East.Clock x s ↔ ∃n : Nat,0<n ∧ s=date*n :=
  (sameClock h _).trans (exactClock (scale b) _)

theorem copyAt (h : Active x b t) (s : Nat) (i : Int) (u : -17≤i) :
    right x (t+s) i=right (row b) s i := by
  rw [Switch.Register.add]
  exact h.now.after s i u

theorem present (h : Active x b t) (u : East.Clock (row b) s) :
    East.Clock x (t+s) := by
  refine ⟨by have := u.1;omega,by have := u.2.1;have := h.phase;omega,?_⟩
  exact fun i l => (copyAt h s i (by omega)).trans
    ((u.2.2 i l).trans (h.initial i (by omega)).symm)

theorem sendAt (h : Active x b t) :
    Visit x (t+date) 8 true ∧ Link x (t+date) 8 true := by
  have u := (first b).gap
  have g : Depth.Gap (right x (t+date)) 8 true :=
    Depth.sameGap u (fun i l => copyAt h _ _ (by unfold Depth.slot at l;omega))
  have f : Frame (right x (t+date)) := fun i l w =>
    (copyAt h _ _ (by omega)).trans (East.frame (seed b) (clock b) i l w)
  exact ⟨⟨present h (clock b),by decide,g⟩,linked (scan f (by decide) g)⟩

theorem incoming (h : Active x b t) (z : ∃i,Flow.Edge x i) :
    ∃r c,Visit x (t+(date+date)) r c ∧ Link x (t+(date+date)) r c := by
  have u := (second b).tick
  have v := present h u
  have w : Frame (right x (t+(date+date))) := fun i l p =>
    (copyAt h _ _ (by omega)).trans (East.frame (seed b) u i l p)
  have a : x 0=true := (h.initial _ (by decide)).trans (edge (seed b)).1
  obtain ⟨r,c,l,g⟩ := Pivot.deep z a v.1
    (fun _ e f => (w _ e (by omega)).trans (Depth.origin _ _ f))
  exact ⟨r,c,⟨v,l,g⟩,linked (scan w l g)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
