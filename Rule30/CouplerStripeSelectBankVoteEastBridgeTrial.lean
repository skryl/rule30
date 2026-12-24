import Rule30.CouplerStripeSelectBankVoteEastBridgeBranch

/-! An input test at an actual connection. All eight cases
have a genuine unbounded transfer chain. The receiver is tested
at the same tick in each row. Later connections can change. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def flag (z : Row) (j : Nat) (p q : Point) (a b : Bool) :=
  (a ^^ output z j p (pair p q)) || (b ^^ output z j p (pair p q+1))

structure Trial (x y z : Row) (j : Nat) (p q : Point) (a b c : Bool)
    (r : Nat) (v : Bool) : Prop where
  patch : Flow.Patch y x (place p (pair p q)) 3
  sender : Link y p.tick p.slot p.side
  sends : Chain y j (Depth.slot p.slot) (first p)
  before : Before y x j p (pair p q)
  dates : ∀u : Nat,u≤pair p q+1 → date y j p u=date x j p u
  ready : date y j p (pair p q+1)<q.tick
  left : output y j p (pair p q)=a
  rightValue : output y j p (pair p q+1)=b
  target : right y q.tick (Depth.slot q.slot)=c
  receiver : Link y q.tick r v
  logic : localOr y q.tick p (pair p q)=flag z j p q a b
  write : right y (q.tick+1) (Depth.slot q.slot)=(c ^^ flag z j p q a b)
  active : flag z j p q a b=true → r=q.slot ∧ Rise.first y q.tick r v=(!c)
  skipped : flag z j p q a b=false → q.slot<r

variable {x z : Row} {j n : Nat} {p q : Point}

theorem trial (h : Seed x j) (m : Hit x j p q n) (f : Reference z x p q.tick (n+1))
    (a b c : Bool) : ∃y r v,Trial x y z j p q a b c r v := by
  obtain ⟨y,g,e,d,u⟩ := pairInput x j p (pair p q) q.tick a b c
  have k := patched g
  have w := kept h (show Visit x p.tick p.slot p.side from m.sender) (Flow.outside k)
  obtain ⟨t,l⟩ := sameSchedule (Flow.outside g) j
  obtain ⟨r,v,o⟩ := again h m k
  obtain ⟨i,s⟩ := chooses m g o
  have j' := h.size
  have ne := Flow.negative p.slot
  obtain ⟨_,edge⟩ := patchEdge h k
  have be := Flow.inherits (beacon h) (Flow.outside k) (by omega)
  have run := proceeds be (by omega : Depth.slot p.slot+1<↑j) edge (first p)
  have logic : localOr y q.tick p (pair p q)=flag z j p q a b := by
    rw [signedTrial m f g,enabled,e,d]
    rfl
  rw [aligned m] at u
  rw [logic] at s
  refine ⟨y,r,v,g,w,run,t,l,?_,e,d,u,o,logic,?_,?_,?_⟩
  · rw [l _ (Nat.le_refl _)]
    exact (both m (Nat.le_refl _)).2
  · rw [←aligned m,nextBit,aligned m,u,logic]
  · intro a
    have b := s.mpr a
    rw [o.answer,Depth.data,b,u]
    exact ⟨rfl,rfl⟩
  intro a
  have e : r≠q.slot := fun l => Bool.noConfusion (a.symm.trans (s.mp l))
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
