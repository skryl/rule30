import Rule30.CouplerStripeSelectBankCascadeResult

/-! Every prefix of a load is itself a valid load. The rank
addresses through the loaded tap and all earlier engines are thus
known before the final bit arrives. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap known defect taller phase inside)

attribute [local irreducible] Carrier.ray

theorem reference (i : Nat) :
    Quartet.Engine Strip.Head.Train.Compare.Order.Bridge.Bank.seed
      ((tap i-1)*interval i+interval i+1) (tap i) (interval i) :=
  Quartet.ofTap (Strip.Head.Train.Compare.Order.Bridge.Bank.clock defect i) (i+1) (Quartet.scale i)

variable {x : Row} {s n i : Nat} {w : Word} {q : Bool}

theorem spacing (l : i<n) : tap i+10≤tap n := by
  have a : tap i<tap n := taller defect l
  have b := (reference i).separate (reference n) (by omega)
  omega

theorem prepared (s : Nat) (w : Word) (l : i≤n) :
    (tap i-1)*interval i+interval i+1≤phase s n w := by
  have a := Strip.Head.Train.Compare.Order.Bridge.Bank.settled defect l
  have b : interval i≤(tap i-1)*interval i :=
    Nat.le_mul_of_pos_left _ (by have e : 1<tap i := inside defect _;omega)
  have c : 0<interval i := Strip.Head.Train.Compare.Order.Bridge.Bank.lapse _
  unfold tap interval at *
  unfold Strip.Head.Train.Compare.Order.Bridge.Bank.ready at a
  unfold phase Strip.Head.Train.Compare.Order.Bridge.Bank.base
    Strip.Head.Train.Compare.Order.Bridge.Bank.ready
  omega

theorem shorter (h : installed x s n w q) (l : i<n) :
    installed x s i w (w i) := by
  have a := spacing l
  refine ⟨Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.earlier h l,Strip.Head.Train.Compare.Order.Bridge.Bank.lower h _ l,?_⟩
  rw [h.1 _ (by omega)]
  exact (reference i).source.stays (prepared _ _ (Nat.le_of_lt l))

theorem slice (h : installed x s n w q) (l : i≤n) :
    installed x s i w (ray x s (tap i)) := by
  rcases Nat.eq_or_lt_of_le l with rfl|a
  · rwa [h.2.1]
  rw [Strip.Head.Train.Compare.Order.Bridge.Bank.lower h _ a]
  exact shorter h a

theorem loaded (h : installed x s n w q) (l : 2≤n) :
    Cascade.Loaded x s := ⟨_,_,slice h l⟩

theorem position (h : installed x s n w q) (l : i≤n) :
    Cascade.index x s i=tap i := known (slice h l)

end Rule30.WriteChain.Select.Bank.Dispatch
