import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailFirst

/-! Two fixed finite programs with only the site 30 pin free.
A four-tick phase shift in the moving coordinates is exact on the
whole infinite row. No receiver locations occur in the encoding. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Carrier (Agree ray background)
open Plan.Packed (ones ones_bit)

def input (q : Bool) : Row := fun j =>
  if j≤0 then background j else if j=30 then q else (0x22a0a2:Nat).testBit (j-1).toNat

theorem left (q : Bool) : Agree 0 (input q) background := by
  intro j l
  rw [input,if_pos l]

theorem pin (q : Bool) : input q 30=q := by rw [input,if_neg (by decide),if_pos rfl]

theorem other (q : Bool) (j : Int) (l : j≠30) : input q j=input false j := by
  rw [input,input,if_neg l,if_neg l]

theorem blank (j : Int) (l : 22<j) : input false j=false := by
  rw [input,if_neg (by omega)]
  split
  · rfl
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (by decide : (0x22a0a2:Nat)<2^22)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem beginning (q : Bool) : Agree 29 (input q) (ray seed 116) := by
  intro j h
  by_cases l : j≤0
  · rw [left q _ l,defect.1.after _ _ l,show ray background 116=background from period 29]
  have a : Shield.pack 116 &&& ones 29=0x22a0a2 := by decide +kernel
  have e := congrArg (fun v : Nat => v.testBit (j-1).toNat) a
  simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : (j-1).toNat<29),
    Bool.and_true] at e
  rw [input,if_neg l,if_neg (by omega),←e,←Shield.packed,
    show (↑(j-1).toNat:Int)+1=j by omega]

private theorem front (d : Nat) :
    ray (input false) d (22+2*↑d)=true ∧
    ∀j : Int,22+2*↑d<j → ray (input false) d j=false := by
  induction d with
  | zero =>
    rw [show ray (input false) 0=input false by funext j;simp [ray,Rule30.run]]
    exact ⟨by decide,blank⟩
  | succ d ih =>
    constructor
    · rw [Carrier.advance,show (22:Int)+2*↑(d+1:Nat)-2=22+2*↑d by omega,
        ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro j l
    rw [Carrier.advance,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem shifted : ray (input false) 4=input true := by
  funext j
  by_cases l : j≤29
  · have h := (beginning false).after 4 j l
    rw [←Carrier.add,Shield.firstPass.later (by decide : 32≤116) _ l] at h
    exact h.trans (beginning true _ l).symm
  by_cases v : j=30
  · subst j;rw [pin];exact (front 4).1
  rw [(front 4).2 _ (by omega),other _ _ v,blank _ (by omega)]

theorem shift (u : Nat) : ray (input false) (u+4)=ray (input true) u := by
  rw [Nat.add_comm,Carrier.add,shifted]

private theorem formula (n : Nat) : ready seed n=(tap n-1)*span n := rfl

private theorem threshold : ready seed 0=116 := by
  rw [formula,Shield.firstRank]
  rfl

theorem loaded (q : Bool) : installed (input q) 5 0 Relay.empty (!q) := by
  have e := Relay.same (a:=116+5) (b:=phase 5 0 Relay.empty)
    (by rw [Relay.congruent]) (by rw [threshold];decide)
    (enough 5 0 Relay.empty) (fun i l => by omega)
  rw [installed]
  refine ⟨?_,?_⟩
  · intro j l
    have b : j≤29 := by rw [Shield.firstRank] at l;omega
    have g := (beginning q).after 5 j b
    rw [←Carrier.add] at g
    exact g.trans (e _ l)
  rw [Shield.firstRank]
  cases q <;> decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
