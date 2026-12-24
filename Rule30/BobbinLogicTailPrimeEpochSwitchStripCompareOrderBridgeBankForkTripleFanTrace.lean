import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanDirect

/-! Reuse the checked checkpoint to read the complete 32-tick
waveform at 87867, with a low neighbor to the west. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)
open Lean Meta Elab
open TideKernel.Checkpoint (num bool proved)
open Packed (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def initialWord := 0x3f3cc0c3

def trace (v : Nat) : Nat → Bool
  | 0 => true
  | k+1 => trace v k && !(frame v k).testBit 87866 &&
    ((frame v k).testBit 87867 == initialWord.testBit k)

private theorem close (v : Nat) (h : frame 0x2473 176768=v) (e : trace v 32=true) :
    trace Packed.checkpoint 32=true := by rw [Packed.checkpoint,h,e]

private def certify : TermElabM Unit := do
  let tag := `Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
  let shared := mkConst (.num (tag ++ `Packed.through) 176768)
  let some (_,_,w) := (← inferType shared).eq? | throwError "expected a packed equality"
  let e ← proved (tag ++ `Wave.bits)
    (mkApp2 (mkConst ``trace) w (num 32)) (bool true) (← mkEqRefl (bool true))
  let pf := mkAppN (mkConst ``close) #[w,shared,e]
  discard <| proved (tag ++ `Wave.done)
    (mkApp2 (mkConst ``trace) (mkConst ``Packed.checkpoint) (num 32)) (bool true) pf

run_elab certify

private theorem atTick {w k t : Nat} (h : trace w k=true) (l : t<k) :
    (frame w t).testBit 87866=false ∧ (frame w t).testBit 87867=initialWord.testBit t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [trace,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
    by_cases e : t=k
    · subst t; exact ⟨h.1.2,h.2⟩
    exact ih h.1.1 (by omega)

theorem first (t : Nat) (l : t<32) :
    ray base (176768+t) 87866=false ∧
    ray base (176768+t) 87867=initialWord.testBit t := by
  have g := atTick done l
  rw [Packed.read _ _ (by decide),Packed.read _ _ (by decide)] at g
  exact g

theorem waveform (t : Nat) (l : 176768≤t) :
    ray base t 87866=false ∧ ray base t 87867=initialWord.testBit (t%32) := by
  have g := first (t%32) (by omega)
  have a := (Packed.fullCycle.later (show 176768≤176768+t%32 by omega)).times ((t-176768)/32)
  unfold Clock.Returns at a
  rw [show 176768+t%32+32*((t-176768)/32)=t by omega] at a
  exact ⟨(a _ (by decide)).trans g.1,(a _ (by decide)).trans g.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
