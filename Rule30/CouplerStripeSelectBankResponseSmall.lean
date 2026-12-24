import Rule30.CouplerStripeSelectBankResponsePeriod

/-! The last emission of the compiler also works for the
two smallest load widths. Its sender bit is the original program
result, repeated with no further instructions. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap installed invert)
attribute [local irreducible] Carrier.ray Cascade.index

variable {x : Row} {s t n : Nat} {w : Word} {q : Bool}

theorem engine (h : installed x s n w q) : Live x s (tap n) (interval n) := by
  exact ⟨(Quartet.installedEngine h).source,fun u l => (invert h _ l).2,
    Strip.Head.Train.Compare.Order.Bridge.Bank.lapse _,Cascade.fourth _⟩

theorem laterThan (s n : Nat) (w : Word) (u k : Nat) :
    u<Dispatch.seek s n w u k := by
  induction k generalizing u with
  | zero => exact Nat.lt_succ_self _
  | succ k ih =>
    rw [Dispatch.seek]
    split
    · omega
    exact Nat.lt_trans (Nat.lt_succ_self _) (ih _)

theorem follows (s t : Nat) (w : Word) (n : Nat) :
    t<Dispatch.delay s t w n := by
  induction n with
  | zero => exact laterThan _ _ _ _ _
  | succ n ih =>
    rw [Dispatch.delay,Dispatch.next]
    exact Nat.lt_trans (by omega) (laterThan _ _ _ _ _)

theorem stamp (h : installed x s n w q) (l : interval n≤t) :
    Cascade.Stamp x (tap n) (s+Dispatch.delay s t w n) := by
  cases n with
  | zero => exact (Dispatch.first h l).2.1
  | succ n =>
    have b := follows s t w n
    rw [Dispatch.delay]
    exact (Dispatch.first h (by omega)).2.1

theorem launch (xs : List Op) (n : Nat) (v : Word) (z : Bool) :
    let x := Dispatch.build xs n v z
    let s := Dispatch.atLoad xs n
    let u := Dispatch.emits xs n v 0 n
    s+interval n<u ∧ Relay.Fire x (tap n) u (Gate.follow xs z) := by
  have h := Dispatch.initial xs n v z
  have b := (Dispatch.schedule (Dispatch.atLoad xs n) n).1
  have y := stamp h b
  have l := follows (Dispatch.atLoad xs n) (Dispatch.trigger (Dispatch.atLoad xs n) n)
    (Dispatch.digits xs n v) n
  have e : ray (Dispatch.build xs n v z)
      (Dispatch.atLoad xs n+Dispatch.delay (Dispatch.atLoad xs n)
        (Dispatch.trigger (Dispatch.atLoad xs n) n) (Dispatch.digits xs n v) n)
      (tap n)=Gate.follow xs z := by
    rw [Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.top h]
    exact (show ∀a b : Bool,((a ^^ b) ^^ b)=a by decide) _ _
  rw [Cascade.Stamp,e] at y
  simp only [Dispatch.emits,Nat.mul_zero,Nat.add_zero]
  exact ⟨by omega,y⟩

end Rule30.WriteChain.Select.Bank.Response
