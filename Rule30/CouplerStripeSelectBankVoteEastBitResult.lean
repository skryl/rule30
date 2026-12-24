import Rule30.CouplerStripeSelectBankVoteEastBitTruth
import Rule30.CouplerStripeSelectBankVoteEastBitFeedback

/-! The two growing rows differ in one initial bit.
For the high bit every clock participates, with an actual CNOT
at every odd clock steering the very next scan. The low CNOT
answers lead to arbitrarily deep receivers on this single row. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem plain (b : Bool) : State (row b) b := fun _ _ => rfl

theorem comparison (b : Bool) :
    Growth (row b) 34 date ∧ Record (row b) date 8 true ∧
    Rise.first (row b) date 8 true=true ∧ Rise.second (row b) date 8 true=b ∧
    Record (row b) (date+date) (next b) false := by
  have v := wire (active (plain b) 0)
  have e : before b 0=0 := Nat.mul_zero _
  rw [e,Nat.zero_add,Switch.Register.start,blank (seed b) _ (by decide),Bool.xor_false] at v
  exact ⟨growth (seed b) (scale b),(records b).1,v.high,v.xor,(records b).2⟩

theorem high (n : Nat) :
    ∃r c,Pair (row true) true n r c ∧
      Rise.second (row true) (start true n) 8 true=(!Depth.odd n) ∧
      (r=9 ↔ Rise.second (row true) (start true n) 8 true=true) ∧
      (10≤r ↔ Rise.second (row true) (start true n) 8 true=false) := by
  obtain ⟨r,c,g⟩ := pair (plain true) ⟨0,edge (seed true)⟩ n
  refine ⟨r,c,g,?_,selected g⟩
  rw [g.source.xor,(memory (plain true) n).1,blank (seed true) _ (by decide),
    Depth.bit,Bool.false_xor,Bool.true_xor]

theorem everyRecord (m : Nat) :
    ask true (2^m-1)=pulse date (m+1) := by
  have h : 0<2^m := Nat.pow_pos (by decide)
  simp only [ask,before,span,if_true,pulse,Nat.pow_succ,date]
  omega

theorem unbounded (d : Nat) :
    ∃n r c,d<r ∧ Pair (row true) true n r c ∧
      Rise.second (row true) (start true n) 8 true=false ∧
      Record (row true) (ask true n) r c ∧ Continues (row true) 34 (ask true n) r c := by
  let m := 2*d+20
  let n := 2^m-1
  obtain ⟨r,c,g,_,_,u⟩ := high n
  have t : ask true n=pulse date (m+1) := everyRecord m
  have v := g.result.visit
  have f := (exactRecord (seed true) (scale true) v).mpr ⟨_,t⟩
  rw [t] at v
  have p := depth (seed true) (clock true) v
  have := Depth.nearSpot r c
  unfold m at p
  exact ⟨n,r,c,by omega,g,u.mp (by omega),f,continues (seed true) g.result.link⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
