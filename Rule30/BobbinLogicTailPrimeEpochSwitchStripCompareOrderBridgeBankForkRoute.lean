import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkLocation

/-! A demultiplexer with no clock read required by the automaton.
Each output is zero unless selected. Both the original value and
the two routed values return at fixed sites of the moving frame. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
open Carrier (ray Agree)
open Clock (Returns)

def answer (q r : Bool) (i t : Nat) := ray (input q r) t i

def tick (k : Nat) := 36+8*k

theorem bit (q r : Bool) (i t : Nat) :
    answer q r i t=(evolve (code q r) t).testBit i := atRay _ _ _

theorem read (q r : Bool) (k v i : Nat) (l : i≤29) :
    answer q r i (tick k+v)=(evolve (code q r) (36+v)).testBit i := by
  rw [tick,show 36+8*k+v=36+v+8*k by omega,←bit,answer,answer]
  exact (((restart q r).1.later (Nat.le_add_right 36 v)).times k) _ (by omega)

theorem route (q r : Bool) (k : Nat) :
    answer q r 3 (tick k)=q ∧ answer q r 8 (tick k)=(q && r) ∧
    answer q r 29 (tick k)=(!q && r) := by
  rw [←Nat.add_zero (tick k),read _ _ _ _ _ (by decide),read _ _ _ _ _ (by decide),
    read _ _ _ _ _ (by decide)]
  cases q <;> cases r <;> decide +kernel

theorem merge (q r : Bool) (k : Nat) :
    answer q r 29 (tick k+2)=(q ^^ r) ∧ answer q r 29 (tick k+3)=r ∧
    answer q r 29 (tick k+7)=(!r) := by
  rw [read _ _ _ _ _ (by decide),read _ _ _ _ _ (by decide),read _ _ _ _ _ (by decide)]
  cases q <;> cases r <;> decide +kernel

theorem restore (q r : Bool) (k : Nat) :
    answer q r 27 (tick k+7)=(!answer q r 8 (tick k)) ∧
    answer q r 28 (tick k+7)=false ∧
    answer q r 29 (tick (k+1))=(answer q r 29 (tick k+7) ^^
      (!answer q r 8 (tick k))) ∧
    answer q r 29 (tick (k+1))=answer q r 29 (tick k) := by
  have x := route q r k
  rw [x.2.1,x.2.2,(route q r (k+1)).2.2,(merge q r k).2.2,
    read _ _ _ _ _ (by decide),read _ _ _ _ _ (by decide)]
  cases q <;> cases r <;> decide +kernel

theorem dispatch (q r : Bool) (k : Nat) : ray (input q r) (tick k) (address q)=r := by
  have a := route q r k
  cases q
  · exact a.2.2.trans (by simp)
  exact a.2.1.trans (by simp)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
