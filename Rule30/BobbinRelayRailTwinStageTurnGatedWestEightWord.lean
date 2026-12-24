import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightGate

/-!
Exact growing word dynamics on the same ordinary spacetime rows.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The entire finite-support east word, with the bit at contact lowest.
The discarded seven bits are the restored western field. -/
def advance (w : Nat) := (evolve (joinWord w) 8) >>> 7

def history (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => advance (history w k)

def Holds (x : Row) (o : Int) (w : Nat) :=
  Wall x o ∧ ∀i : Nat, x (o+↑i)=w.testBit i

variable {x : Row} {o : Int} {w : Nat}

theorem placed (w : Nat) : Holds (seed w) 0 w := by
  refine ⟨wall _,?_⟩
  intro i
  rw [Int.zero_add]
  exact (launch w).1 i

theorem whole (h : Holds x o w) (i : Nat) :
    (joinWord w).testBit i=x (o-16+↑i) := by
  by_cases v : i<16
  · have a := join_left (j:=0) (L:=1) (x:=13318) (y:=w) (by decide) v
    simp only [bit,Nat.one_mul,Nat.add_zero] at a
    rw [joinWord,a,show o-16+↑i=o-1-↑(15-i : Nat) by omega,h.1]
    exact front ⟨i,v⟩
  have a := join_right (j:=0) (L:=1) (x:=13318) (y:=w) (show 16≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at a
  rw [joinWord,a,←h.2,show o+↑(i-16 : Nat)=o-16+↑i by omega]

theorem moves (h : Holds x o w) : Holds (Rule30.run x 8) (o-1) (advance w) := by
  refine ⟨restore h.1,?_⟩
  intro i
  have e := clock x (o-16) (joinWord w) (i+24) (fun j _ => whole h j) 8 (i+7) (by omega)
  rw [show o-16+↑(i+7 : Nat)+↑(8 : Nat)=o-1+↑i by omega] at e
  rw [advance,Nat.testBit_shiftRight,Nat.add_comm 7 i]
  exact e.symm

theorem orbit (h : Holds x o w) (k : Nat) :
    Holds (Rule30.run x (8*k)) (o-↑k) (history w k) := by
  induction k with
  | zero =>
    rw [history,Nat.mul_zero,Rule30.run,show o-↑(0:Nat)=o by omega]
    exact h
  | succ k ih =>
    rw [history,Nat.mul_succ,Rule30.run_add,show o-↑(k+1 : Nat)=o-↑k-1 by omega]
    exact moves ih

theorem bitAt (w k : Nat) : site (seed w) 0 k=(history w k).testBit 0 := by
  have g := (orbit (placed w) k).2 0
  rw [show (0:Int)-↑k+↑(0:Nat)=0-↑k by omega] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
