import Rule30.CouplerStripeRiseOffsetReturn
import Rule30.CouplerStripeFlowMergeCycle

/-! When a fixed east block returns, every handoff wholly inside
that block repeats at the same delay. This compares gate values and
timing on the unmodified orbit, without injecting a second signal. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Flow (site)

structure Copies (x : Row) (i : Int) (s t n : Nat) : Prop where
  date : Flow.date x 31 i (s+t) n=s+Flow.date x 31 i t n
  pause : Flow.pause x 31 i (s+t) n=Flow.pause x 31 i t n
  source : Flow.output x 31 i (s+t) n=Flow.output x 31 i t n
  target : Flow.operand x 31 i (s+t) n=Flow.operand x 31 i t n

variable {x : Row} {s t m k n : Nat} {i r : Int} {a : Bool}

theorem copies (c : Cycle x r s) (e : r≤site i n-1) (t : Nat) :
    Copies x i s t n := by
  have d := Flow.Merge.shiftDate (i:=i) (n:=n) c (by omega) 31 t
  refine ⟨d,?_,?_,?_⟩
  · rw [Flow.pause,Flow.pause,d,Flow.wait,Flow.wait,Flow.Merge.shiftSearch c (by omega)]
  · rw [Flow.output,Flow.output,d]
    exact c.later _ _ (by omega)
  rw [Flow.operand,Flow.operand,d]
  exact c.later _ _ e

theorem recover (p : Pivot.Enabled x) (h : First x (spot k a))
    (e : -14-↑m≤slot k) (v : Nat) : Flow.Link x (tick (unit m v)) k true a := by
  have c := returnAt p e v
  have l : slot k<spot k a := by have := Depth.nearSpot k a;unfold slot;omega
  have g : First (frame x (unit m v)) (spot k a) :=
    ⟨h.neg,(c _ (by omega)).trans h.bit,fun j u b => (c _ (by omega)).trans (h.clear j u b)⟩
  obtain ⟨d,w,_,u,f⟩ := observed p (positive m v) g
  have z := Depth.nearSpot d w
  have y := Depth.nearSpot k a
  have b : d=k := by omega
  subst d
  have b : w=a := by
    cases w <;> cases a <;> simp [spot] at f ⊢ <;> omega
  rwa [b] at u

theorem replay (p : Pivot.Enabled x) (h : First x (spot k a)) (n : Nat)
    (l : -14-↑m≤site (slot k) n-1) (v : Nat) :
    let s := tick (unit m v)
    Flow.Link x s k true a ∧ Flow.output x 31 (slot k) (Flow.begin s k a) 0=(!Depth.data x k) ∧
      ∀j : Nat,j≤n → Copies x (slot k) s (Depth.finish k a) j := by
  have e : -14-↑m≤slot k := by unfold site at l;omega
  have g := recover p h e v
  refine ⟨g,?_,fun j w => copies (returnAt p l v) (by unfold site;omega) _⟩
  rw [g.reply,Depth.data,Depth.data,returnAt p e v _ (Int.le_refl _)]
  simp

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
