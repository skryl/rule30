import Rule30.CouplerStripeSelectBankVoteEastLink

/-! Every clock match finds a gap. A narrow strip at
the western edge supplies the same time budget on all eastern
inputs. Doubling clears the current marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Visit (x : Row) (s k : Nat) (a : Bool) : Prop where
  tick : Clock x s
  size : 8≤k
  gap : Depth.Gap (right x s) k a

variable {x : Row} {j k r s : Nat} {a b : Bool}

theorem visit (h : Seed x j) (u : Clock x s) : ∃k a,Visit x s k a := by
  obtain ⟨k,a,l,z⟩ := Pivot.deep ⟨0,edge h⟩ (edge h).1 u.1
    (fun i y v => (u.2.2 i y).trans (blank h i v))
  exact ⟨k,a,u,l,z⟩

theorem launch (h : Seed x j) (u : Visit x s k a) : Link x s k a :=
  linked (scan (frame h u.tick) u.size u.gap)

theorem fixed (h : Seed x j) (u : Visit x s k a) (v : Visit x s r b) :
    k=r ∧ a=b := unique (launch h u).scan (launch h v).scan

theorem budget (h : Seed x j) (u : Visit x s k a) : k+11≤s := by
  obtain ⟨l,y,_⟩ := u.tick
  have e : right x s (22-2*↑s)=true := by
    rw [Switch.Register.west,Int.sub_add_cancel,h.west.after _ _ (by decide)]
    exact Rise.border s (by omega) (by omega)
  have := Depth.nearSpot k a
  by_cases b : k+11≤s
  · exact b
  rw [u.gap.clear _ (by omega) (by omega)] at e
  contradiction

theorem prefixCycle (h : Seed x j) (u : Visit x s k a) :
    Cycle x (Depth.spot k a+1) s := by
  intro i l
  by_cases v : 0≤i
  · exact u.tick.2.2 _ (by omega)
  exact (u.gap.clear _ (by omega) (by omega)).trans (blank h _ (by omega)).symm

theorem earlier (h : Seed x j) (u : Visit x s k a) (v : Visit x (s+s) r b) :
    Depth.spot r b<Depth.spot k a := by
  have e := (prefixCycle h u).double
  rw [Nat.mul_two] at e
  have y := v.gap.mark
  have := Depth.nearSpot r b
  have := v.size
  by_cases z : Depth.spot r b<Depth.spot k a
  · exact z
  rw [e _ (by omega),blank h _ (by omega)] at y
  contradiction

theorem order (h : Seed x j) (u : Visit x s k a) (v : Visit x (s+s) r b) :
    k<r ∨ (k=r ∧ a=true ∧ b=false) := by
  have z := earlier h u v
  cases a <;> cases b <;> simp [Depth.spot] at z ⊢ <;> omega

end Rule30.WriteChain.Select.Bank.Vote.East
