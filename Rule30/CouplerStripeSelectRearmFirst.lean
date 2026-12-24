import Rule30.CouplerStripeSelectRearmClear
import Rule30.CouplerStripeSelectRearmLoad

/-! The marker is silent until the entire finite chain has
delivered its address. This proof places no bound on program size. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
open Code (Entry Has)

theorem opening {x : Row} {b : Bool} (xs : List Entry) (n : Nat)
    (h : Has x (xs++[(n,last)]) b) : nearby x (Code.size (xs++[(n,last)]))=0 := by
  cases xs with
  | nil =>
    rw [List.nil_append] at *
    rw [Code.grow]
    exact newBlock h.ready
  | cons a xs =>
    rw [List.cons_append] at *
    rw [Code.grow]
    exact newBlock h.ready

theorem quietPrefix {x : Row} {b f : Bool} (xs : List Entry) (n : Nat)
    (h : Has x (xs++[(n,last)]) b)
    (v : mark (right x (Code.elapsed (xs++[(n,last)]))) 0 f)
    (t : Nat) (l : t<Code.elapsed (xs++[(n,last)])) :
    ¬mark (right x t) (Code.size (xs++[(n,last)])-2*↑t) f := by
  induction xs generalizing x b t with
  | nil =>
    rw [List.nil_append] at *
    rw [Code.elapsed,Code.elapsed,Nat.add_zero] at v l
    rw [Code.grow]
    exact absent h.ready t l (.inr ⟨v.current,rfl⟩)
  | cons a xs ih =>
    rw [List.cons_append] at *
    rw [Code.elapsed,Switch.Register.add] at v
    rw [Code.elapsed] at l
    rw [Code.grow]
    by_cases u : t<delay a.1
    · exact absent h.ready t u (.inl (opening xs n h.step))
    rw [show port (Code.size (xs++[(n,last)])) a.1-2*↑t=
      Code.size (xs++[(n,last)])-2*↑(t-delay a.1:Nat) by unfold port;omega]
    have g := ih h.step v (t-delay a.1) (by omega)
    rwa [←Switch.Register.add,show delay a.1+(t-delay a.1)=t by omega] at g

theorem silent (f : Bool) (xs : List Entry) (n : Nat) (b : Bool) (t : Nat)
    (l : t<Code.elapsed (xs++[(n,last)])) :
    ¬mark (right (field f (xs++[(n,last)]) b) t) (Code.size (xs++[(n,last)])-2*↑t) f :=
  quietPrefix xs n (ready f _ b) (armed f _ b).pattern _ l

end Rule30.WriteChain.Select.Rearm
