import Rule30.CouplerStripeSelectBankVoteEastBridgeTest
import Rule30.CouplerStripeSelectBankVoteEastBridgeOrbit
import Rule30.CouplerStripeSelectBankVoteEastBridgeTrial

/-! For every finite eastern word and every index there
is a unique pair of consecutive launches under the frontier test.
Both actual operands in the last gate precede the next launch.
The comparison row only identifies the signs of that gate. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Connection (x z : Row) (j : Nat) (p q : Point) (n : Nat) : Prop where
  path : Hit x j p q n
  sends : Chain x j (Depth.slot p.slot) (first p)
  delivers : ∀i : Nat,i≤pair p q →
    date x j p i<date x j p (i+1) ∧ date x j p (i+1)<q.tick
  reference : Reference z x p q.tick (n+1)
  differs : Diff x z j p n
  gates : ∀i : Nat,i≤pair p q →
    right x (q.tick+1) (place p i-2)=
      (right x q.tick (place p i-2) ^^ enabled x z j p i) ∧
    (enabled x z j p i=true ↔ n≤i+1)
  active : enabled x z j p (pair p q)=true
  source : output x j q 0=right x (q.tick+1) (Depth.slot q.slot)
  restarts : Chain x j (Depth.slot q.slot) (first q)
  trials : ∀a b c,∃y r v,Trial x y z j p q a b c r v

variable {x : Row} {j n : Nat} {p q : Point}

theorem connection (h : Seed x j) (a : Hit x j p q n) : ∃z,Connection x z j p q n := by
  obtain ⟨z,_,f⟩ := reference x p q.tick (n+1)
  refine ⟨z,a,chain h a.sender,fun _ l => both a l,f,?_,fun _ l => evaluate a f l,
    ?_,received h a,chain h a.receiver,trial h a f⟩
  · exact (difference f j (Nat.le_succ n)).mpr ⟨fun _ l => clear a l,high a⟩
  exact (evaluate a f (Nat.le_refl _)).2.mpr (lastPair a).2

theorem firstTest (h : Seed x j) (a : Next x j p q n) :
    Test x p q.tick ∧ ∀t : Nat,Test x p t → q.tick≤t := by
  refine ⟨accepted h a.toHit,?_⟩
  intro t z
  obtain ⟨r,i,rfl,v⟩ := found h a.sender z
  exact a.earliest _ _ v

theorem every (h : Seed x j) (i : Nat) :
    ∃p q n z,At x j i p ∧ At x j (i+1) q ∧ Next x j p q n ∧
      8+i≤p.slot ∧ p.slot<q.slot ∧ Test x p q.tick ∧
      (∀t : Nat,Test x p t → q.tick≤t) ∧ Connection x z j p q n := by
  obtain ⟨p,q,n,u,v,a⟩ := live h i
  obtain ⟨z,f⟩ := connection h a.toHit
  have e := firstTest h a
  exact ⟨p,q,n,z,u,v,a,(grows u).1,advance a.toHit,e.1,e.2,f⟩

theorem arbitraryLength (h : Seed x j) (a : Ready x p) (m w : Nat) :
    ∃q n z,Connection x z j p q n ∧ m≤pair p q ∧ w<q.tick := by
  obtain ⟨q,n,g,l,u⟩ := long h a (m+1) w
  obtain ⟨z,f⟩ := connection h g
  have := lastPair g
  exact ⟨q,n,z,f,by omega,u⟩

theorem binary (w : List Bool) (i : Nat) :
    let x := encode w
    let j := w.length+32
    ∃p q n z,At x j i p ∧ At x j (i+1) q ∧ Next x j p q n ∧
      8+i≤p.slot ∧ p.slot<q.slot ∧ Test x p q.tick ∧
      (∀t : Nat,Test x p t → q.tick≤t) ∧ Connection x z j p q n :=
  every (East.word w) i

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
