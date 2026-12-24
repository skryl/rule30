import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicGate

/-! At these thirteen receivers, both polarities occur on
the same orbit. Each receives the current value on ray 29,
negates it, and returns to the high state. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
open Carrier (ray Agree)
open Clock (Returns)
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def sites : List Nat := [93,105,130,134,150,162,177,188,226,294,303,335,370]

def port (i : Nat) := sites.getD i 0

theorem limits : ∀i : Fin 13,93≤port i.val ∧ port i.val≤370 := by decide +kernel

theorem consecutive : ∀i : Fin 12,port i.val+4≤port (i.val+1) := by decide +kernel

theorem separated {i j : Nat} (h : i<j) (l : j<13) : port i+4≤port j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a : port j+4≤port (j+1) := consecutive ⟨j,by omega⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
    · exact a
    have v := ih e (by omega)
    omega

theorem period (b : Bool) : Returns (refRow b) 370 656 8 := by
  have e : word (code false b) (656+8) 371=word (code false b) 656 371 := by
    cases b <;> decide +kernel
  exact Fork.returns e

def valid (b : Bool) (n j : Nat) :=
  let w := evolve (code false b) (656+4*n)
  let v := b ^^ decide (n=0)
  (w.testBit 29 == v) && (w.testBit (j-2) == v) &&
    (!w.testBit (j-1)) && w.testBit j

theorem table : ∀b : Bool,∀n : Fin 2,∀i : Fin 13,valid b n.val (port i.val)=true := by
  decide +kernel

def seen (b : Bool) (j : Nat) :=
  (List.range 8).any (fun u => (evolve (code false b) (656+u)).testBit j)

theorem check : ∀b : Bool,∀i : Fin 341,seen b (29+i.val)=true := by decide +kernel

theorem covered (b : Bool) (j : Nat) (l : 29≤j) (r : j<370) :
    ∃u : Nat,u<8 ∧ ray (refRow b) (656+u) j=true := by
  have h := check b ⟨j-29,by omega⟩
  rw [show 29+(⟨j-29,by omega⟩ : Fin 341).val=j by dsimp;omega,seen,List.any_eq_true] at h
  obtain ⟨u,g,e⟩ := h
  exact ⟨u,List.mem_range.mp g,(atRay _ _ _).trans e⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
