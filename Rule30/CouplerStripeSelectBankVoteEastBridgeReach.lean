import Rule30.CouplerStripeSelectBankVoteEastBridgeJoin

/-! Every previously blocked launch repeats with exactly
the same marker at odd multiples. Eventually even a very long
chain has reached this site before a repetition. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {j n i : Nat} {p q r : Point}

theorem delayed (h : Seed x j) (a : Ready x p) (b : Ready x q)
    (e : marker q=place p n) (w : Nat) :
    ∃r,Hit x j p r n ∧ w<r.tick ∧ marker r=marker q := by
  change Visit x q.tick q.slot q.side at b
  let d := date x j p (n+1)+w
  let t := q.tick*(2*d+1)
  have l : d<t := by
    have u := Nat.mul_le_mul_right (2*d+1) (show 1≤q.tick from b.tick.1)
    rw [Nat.one_mul] at u
    unfold t
    omega
  have v : date x j p (n+1)<t ∧ w<t := by unfold d at l;omega
  exact ⟨⟨t,q.slot,q.side⟩,⟨a,odd h b d,e,v.1⟩,v.2,rfl⟩

theorem reaches (h : Seed x j) (a : Ready x p) :
    ∃q n,Hit x j p q n := by
  change Visit x p.tick p.slot p.side at a
  obtain ⟨r,b,g⟩ := visit h (atTime a.tick 1)
  obtain ⟨k,c,z⟩ := visit h (atTime a.tick 2)
  rw [twice,show pulse p.tick 0=p.tick by simp [pulse]] at g
  rw [twice,twice,show pulse p.tick 0=p.tick by simp [pulse]] at z
  have u := advances h a g z
  let q : Point := ⟨p.tick+p.tick+(p.tick+p.tick),k,c⟩
  let n := (place p 0-marker q).toNat
  have e : marker q=place p n := by
    have l := atMarker q
    change -2*↑k≤marker q ∧ marker q≤ -2*↑k+1 at l
    rw [level]
    unfold n
    rw [level]
    omega
  obtain ⟨v,f,_⟩ := delayed h (p:=p) (q:=q) a z e 0
  exact ⟨v,n,f⟩

theorem long (h : Seed x j) (a : Ready x p) (m w : Nat) :
    ∃q n,Hit x j p q n ∧ m≤n ∧ w<q.tick := by
  change Visit x p.tick p.slot p.side at a
  let d := 2*p.slot+m
  obtain ⟨k,b,v⟩ := visit h (atTime a.tick d)
  let q : Point := ⟨pulse p.tick d,k,b⟩
  have z : marker q< -14-↑d := depth h a.tick v
  let n := (place p 0-marker q).toNat
  have e : marker q=place p n ∧ m≤n := by
    rw [level]
    unfold n
    rw [level]
    unfold d at z
    omega
  obtain ⟨u,f,l,_⟩ := delayed h (p:=p) (q:=q) a v e.1 w
  exact ⟨u,n,f,e.2,l⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
