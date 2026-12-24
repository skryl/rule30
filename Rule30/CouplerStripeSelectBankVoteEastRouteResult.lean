import Rule30.CouplerStripeSelectBankVoteEastRouteTrial

/-! At every step, on every finite eastern input, a test
of only three initial cells changes the very next selected write.
The entire earlier selection history survives on every trial. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x : Row} {j i : Nat} {p : Point}

theorem changed (h : Seed x j) (a : At x j i p) :
    let y := Flow.change x (Depth.slot p.slot)
    Archive x y j i ∧ At y j i p ∧
      Bridge.output y j p 0=(!Bridge.output x j p 0) := by
  let y := Flow.change x (Depth.slot p.slot)
  have u := Flow.eastern x (Depth.slot p.slot)
  have e : place p 0=Depth.slot p.slot := by simp [place,Flow.site]
  have z := Switch.Register.flip u (Bridge.first p)
  rw [Flow.oppositeAt] at z
  refine ⟨archive h a u,stable h a u,?_⟩
  rw [Bridge.read,Bridge.read,e]
  exact (show ∀a b c : Bool,(a ^^ b)=(!c ^^ c) → a=(!b) by decide) _ _ _ z

theorem here (h : Seed x j) (a : At x j i p) :
    ∃q d e,Next x j p q ∧ At x j (i+1) q ∧ Signs x j p q d e ∧
      Bridge.output x j q 0=right x (q.tick+1) (Depth.slot q.slot) ∧
      (∀b c z,∃y r,Trial x y j i p q r b c z d e) := by
  obtain ⟨q,v⟩ := next h (ready a)
  obtain ⟨d,e,s⟩ := signs v.toPass
  exact ⟨q,d,e,v,.step a v,s,receive h (fun _ _ => rfl) v.toPass,trial h a v s⟩

theorem binary (w : List Bool) (i : Nat) :
    let x := encode w
    let j := w.length+32
    ∃p q d e,At x j i p ∧ 8+i≤p.slot ∧ Next x j p q ∧ At x j (i+1) q ∧
      Signs x j p q d e ∧
      Bridge.output x j q 0=right x (q.tick+1) (Depth.slot q.slot) ∧
      (∀b c z,∃y r,Trial x y j i p q r b c z d e) := by
  obtain ⟨p,a⟩ := every (East.word w) i
  obtain ⟨q,d,e,v⟩ := here (East.word w) a
  exact ⟨p,q,d,e,a,grows a,v⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route
