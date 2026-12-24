import Rule30.CouplerStripeSelectBankVoteEastCadenceToggle
import Rule30.CouplerStripeSelectBankVoteEastCadenceWindow

/-! One geometric observation rule on each finite eastern
input. For every n, beyond a finite threshold, every run of n+1
selected launches repeatedly processes the same variable 2n-bit
word. The following launch uses it as an address selector. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

structure Reuse (x : Row) (j s r n : Nat) (q : Point) (z : Row) : Prop where
  experiment : Experiment x z j s r n q
  allRows : ∀y,Patch x y q.slot (2*n+3) → Scale y s
  switches : ∀y,Patch x y q.slot (2*n+3) → ∀k : Nat,k<2*n+3 →
    History x y s (r+n) ∧ History x (alter y q k) s (r+n) ∧
    ∀i : Nat,r≤i → i≤r+n → ∃p,Read x y j s i n p q ∧
      Read x (alter y q k) j s i n p q ∧ Response y j p q k

variable {x : Row} {j s r n b : Nat}

theorem useAt (h : Seed x j) (c : Scale x s) (v : Room s j r (r+n) n) :
    ∃q z,Reuse x j s r n q z := by
  obtain ⟨q,z,e⟩ := experiment h c.clock v
  exact ⟨q,z,e,fun _ f => Route.scale (Route.east e.final.ready (Flow.outside f)) c,
    fun _ f _ l => repeated h c.clock e.final v f l⟩

theorem atRank (h : Seed x j) (c : Scale x s) (v : weight s j≤2^b) (l : 4*b+14*n≤r) :
    ∃q z,Reuse x j s r n q z :=
  useAt h c (enough c.clock.1 v l)

theorem forever (h : Seed x j) (c : Scale x s) (n : Nat) :
    ∃m,∀r : Nat,m≤r → ∃q z,Reuse x j s r n q z := by
  obtain ⟨m,v⟩ := threshold s j n c.clock.1
  exact ⟨m,fun r l => useAt h c (v r l)⟩

theorem binary (w : List Bool) :
    ∃s,Scale (encode w) s ∧ ∀n : Nat,∃m,∀r : Nat,m≤r →
      ∃q z,Reuse (encode w) (w.length+32) s r n q z := by
  obtain ⟨s,_,c⟩ := East.bounded (East.word w)
  exact ⟨s,c,forever (East.word w) c⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
