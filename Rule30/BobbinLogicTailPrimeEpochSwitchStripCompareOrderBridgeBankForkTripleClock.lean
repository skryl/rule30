import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTriple

/-! All three pieces of information are simultaneously present
forever. In each pair differing at S the first difference passes
to ray 400 at a time determined by Q and R. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
open Carrier (ray Agree)
open Clock (Returns)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def settle (q r : Bool) := if q then (if r then 484 else 506) else (if r then 507 else 519)

private theorem check :
    ∀q r s : Bool,word (program q r s) (settle q r+16) 401=
      word (program q r s) (settle q r) 401 := by decide +kernel

private theorem difference : ∀q r : Bool,
    (word (program q r false) (settle q r) 401 ^^^
     word (program q r true) (settle q r) 401)=2^400 ∧
    word (program q r false) (settle q r-1) 400≠
     word (program q r true) (settle q r-1) 400 := by decide +kernel

theorem clock (q r s : Bool) :
    Returns (device q r s) 400 (settle q r) 16 := returns (check q r s)

theorem upper (q r : Bool) (u : Nat) (l : settle q r≤u) :
    Address (device q r false) (device q r true) u 400 := by
  have g : word (program q r false) (settle q r) 400=
      word (program q r true) (settle q r) 400 := by
    cases q <;> cases r <;> decide +kernel
  have b := congrArg (fun v : Nat => v.testBit 400) (difference q r).1
  simp only [Nat.testBit_xor,word,Nat.testBit_and,Plan.Packed.ones_bit,
    decide_eq_true (by decide : 400<401),Bool.and_true,Nat.testBit_two_pow] at b
  refine permanent ⟨same g,?_⟩ (clock _ _ false) (clock _ _ true) (by decide) l
  rw [device,device,show (400:Int)=↑(400:Nat) by rfl,atRay,atRay]
  intro e
  rw [e,Bool.xor_self] at b
  contradiction

theorem earliest (q r : Bool) (u : Nat) :
    Address (device q r false) (device q r true) u 400 ↔ settle q r≤u := by
  refine ⟨?_,upper q r u⟩
  intro g
  by_cases a : settle q r≤u
  · exact a
  have c := common g.1 (show u≤settle q r-1 by omega)
  apply False.elim
  apply (difference q r).2
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [word,Nat.testBit_and,Plan.Packed.ones_bit]
  by_cases d : i<400
  · have e := c i (by omega)
    rw [device,device,atRay,atRay] at e
    rw [e]
  simp [d]

def visit (k : Nat) := 522+16*k

theorem read (q r s : Bool) (k v i : Nat) (l : i≤400) :
    get q r s i (visit k+v)=(evolve (program q r s) (522+v)).testBit i := by
  have a : settle q r≤522 := by cases q <;> cases r <;> decide
  rw [visit,show 522+16*k+v=522+v+16*k by omega,get,←atRay]
  exact (((clock q r s).later (Nat.le_trans a (Nat.le_add_right 522 v))).times k) _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
