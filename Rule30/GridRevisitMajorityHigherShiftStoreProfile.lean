import Rule30.GridRevisitMajorityHigherShiftStoreChart

/-!
Interpret the finite chart as an actual marked row. At the three
checked delays, the first differences are permanent protected bits.
Every intervening site has a high predecessor at least once every
sixteen ticks.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Chart
open Transit.Wake
open Carrier (ray background)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option Elab.async false

def sample (j : Int) := if j≤0 then background j else word.testBit (j.toNat-1)

theorem marked : Mark sample 0 := by
  constructor
  · rw [start];exact fun _ l=>if_pos l
  rw [start,sample,if_neg (by decide),show (1:Int).toNat-1=0 by rfl,mark]
  decide

private theorem input (t : Nat) : Example.port t=Commands.pair (ray sample t) 0 := by
  have u := (marked.after t).left
  rw [Nat.zero_add] at u
  have v := cycle (t%4) (t/4)
  rw [Nat.mod_add_div] at v
  rw [Example.port,←v,Commands.pair,Commands.pair,u _ (by decide),u _ (by decide)]

theorem bit (t j : Nat) : (packed t).testBit j=ray sample t (j+1) := by
  induction t generalizing j with
  | zero => rw [start,sample,if_neg (by omega),packed,show (↑j+1:Int).toNat-1=j by omega]
  | succ t ih =>
    rw [packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Example.padded _ _ _ ih (input t),Example.padded _ _ _ ih (input t),
      Example.padded _ _ _ ih (input t),Carrier.advance]
    simp [localRule]
    congr 2 <;> first | omega | (congr 1 <;> omega)

theorem mask_bit (n i : Nat) : (mask n).testBit i=decide (i<n) := by
  rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem check {p j : Nat} (dv : 4∣p) (pos : 0<p) (lo : 0<j) (f : good p j) :
    Rail sample p j := by
  have eq : Closed sample p (↑j-1) := by
    intro k l
    by_cases low : k≤0
    · exact marked.base dv _ low
    have e := congrArg (fun r => Nat.testBit r (k-1).toNat) f.1
    simp only [Nat.testBit_and,Nat.testBit_xor,mask_bit,
      decide_eq_true (show (k-1).toNat<j-1 by omega),Bool.and_true,Nat.zero_testBit,
      bit,show (↑(k-1).toNat:Int)+1=k by omega] at e
    rw [sample,if_neg (by omega),show k.toNat-1=(k-1).toNat by omega]
    exact (by decide : ∀a b : Bool, (a ^^ b)=false → b=a) _ _ e
  apply resolve eq pos
  have mismatch := f.2
  rw [bit,bit,show (↑(j-1:Nat):Int)+1=j by omega,Carrier.add] at mismatch
  exact fun e=>mismatch (e _ (Int.le_refl _))

theorem firstRail : Rail sample 4 30 := check (j:=30) (by decide) (by decide) (by decide) first
theorem secondRail : Rail sample 8 118 := check (j:=118) (by decide) (by decide) (by decide) second
theorem thirdRail : Rail sample 16 214124 := check (j:=214124) (by decide) (by decide) (by decide) third

private theorem lit_bit {n j : Nat} (e : (lit n).testBit j=true) :
    ∃t,t<n ∧ (packed t).testBit j=true := by
  induction n with
  | zero => simp [lit] at e
  | succ n ih =>
    rw [lit,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with a|a
    · exact ⟨n,by omega,a⟩
    obtain ⟨t,l,g⟩ := ih a
    exact ⟨t,by omega,g⟩

private theorem omitted (k : Nat) {j : Nat} (e : j≠k) :
    ((1:Nat) <<< k).testBit j=false := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [e,Ne.symm e]

theorem lights {j : Nat} (lo : 0<j) (hi : j<214124)
    (a : j≠29) (b : j≠117) (c : j≠214123) :
    ∃t,t<16 ∧ ray sample t j=true := by
  have e := congrArg (fun k=>Nat.testBit k (j-1)) coverage
  have d : skips.testBit (j-1)=false := by
    simp only [skips,Nat.testBit_or,omitted 28 (j:=j-1) (by omega),
      omitted 116 (j:=j-1) (by omega),omitted 214122 (j:=j-1) (by omega),Bool.or_false]
  simp only [Nat.testBit_and,Nat.testBit_or,d,Bool.or_false,mask_bit,
    decide_eq_true (show j-1<214123 by omega),Bool.and_true] at e
  obtain ⟨t,l,g⟩ := lit_bit e
  rw [bit,show (↑(j-1:Nat):Int)+1=j by omega] at g
  exact ⟨t,l,g⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Chart
