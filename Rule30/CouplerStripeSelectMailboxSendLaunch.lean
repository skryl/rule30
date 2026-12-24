import Rule30.CouplerStripeSelectMailboxSendSync

/-! Every unprepared higher register can use one nonlinear truth table on all four input assignments. Its first emission implements a hold or toggle up to a common polarity. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Strip.Head.Train.Compare.Order (shift)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap installed displacement)
open Rule30.WriteChain.Bank.Degree (Word)

namespace Send

open Bank.Cascade (index settledAt)
open Bank.Response (ready)
attribute [local irreducible] Carrier.ray build index settledAt

def waitFor (x : Row) (s i : Nat) := settledAt x s i+index x s i+29

def start (f : Bool → Bool → Row) (s i bound : Nat) :=
  max bound (max (max (waitFor (f false false) s i) (waitFor (f false true) s i))
    (max (waitFor (f true false) s i) (waitFor (f true true) s i)))

theorem enough {f : Bool → Bool → Row} {s i bound u : Nat} (l : start f s i bound≤u)
    (a b : Bool) :
    settledAt (f a b) s i≤s+u ∧ index (f a b) s i+29≤s+u := by
  unfold start waitFor at l
  cases a <;> cases b <;> omega

theorem different {f : Bool → Bool → Row} {s n i bound : Nat} {w : Word} {c : Bool}
    (h : ∀a b,installed (f a b) s n w (c ^^ Logic.q a b)) (r : n<i) :
    ∃u e,start f s i bound≤u ∧ u<start f s i bound+Bank.interval i ∧
      ∀b,Bank.Response.bit (f false b) s i u=(b ^^ e) := by
  let v := start f s i bound
  have l : ready (f false false) (f false true) s s i≤v := by
    have a := (enough (f:=f) (s:=s) (i:=i) (bound:=bound) (Nat.le_refl v) false false).1
    have b := (enough (f:=f) (s:=s) (i:=i) (bound:=bound) (Nat.le_refl v) false true).1
    unfold ready;omega
  have d : (c ^^ Logic.q false false)≠(c ^^ Logic.q false true) := by cases c <;> decide
  obtain ⟨u,a,b,z⟩ := Bank.Response.separates (h false false) (h false true) r l
    (fun y => d y.1)
  refine ⟨u,Bank.Response.bit (f false false) s i u,a,b,?_⟩
  intro k
  cases k
  · rw [Bool.false_xor]
  exact (show ∀x y : Bool,x≠y → y=(true ^^ x) by decide) _ _ z

theorem command (m n : Nat) (w : Word) (c : Bool) (i bound : Nat) (r : n<i) :
    let f := build m n w c
    let s := whenAt m
    ∃u e,bound≤u ∧ u<start f s i bound+Bank.interval i ∧ ∀a b,
      Bank.Response.Operation (f a b) s i u (Logic.q a b ^^ e) := by
  let f := build m n w c
  let s := whenAt m
  have h : ∀a b,installed (f a b) s n w (c ^^ Logic.q a b) := loaded _ _ _ _
  obtain ⟨u,e,l,d,j⟩ := different (bound:=bound) h r
  refine ⟨u,e,Nat.le_trans (Nat.le_max_left _ _) l,d,?_⟩
  intro a b
  have p := (enough l a b).1
  obtain ⟨z,k⟩ := enough l false (Logic.q a b)
  apply Bank.Response.holds (h a b) r p
  exact (matchBit (parallel _ _ _ _ _ _) (h a b) (h false (Logic.q a b)) i u p z k).trans (j _)

end Send

end Rule30.WriteChain.Select.Mailbox
