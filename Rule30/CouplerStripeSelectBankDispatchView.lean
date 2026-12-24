import Rule30.CouplerStripeSelectBankDispatchClock

/-! At each trigger the staggered commands are a fixed
triangular recoding of the simultaneous tap bits. The recoding
is independent of the program, load time and later registers. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word renewed)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap invert taller defect)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)
attribute [local irreducible] Carrier.ray Cascade.index Cascade.leave

def key (i : Nat) (w : Word) := !adjustment 3 (interval i) i w

def view (w : Word) (i : Nat) := w i ^^ key i w

variable {x : Row} {s r t n i : Nat} {w z : Word} {q b : Bool}

theorem referred (h : installed x s n w q) (g : installed x r n z b)
    (l : 2≤n) (a : i≤n) (t : Nat) :
    Cascade.leave x s t i=Cascade.leave x r t i := by
  have y := loaded h l
  have f := loaded g l
  induction i with
  | zero =>
    have c := Cascade.launch y t
    have d := Cascade.launch f t
    rw [position h a] at c
    rw [position g a] at d
    exact Cascade.unique c d
  | succ i ih =>
    have k : i≤n := by omega
    have c := Cascade.after y t i
    have d := Cascade.after f t i
    rw [position h a,Cascade.arrive,Cascade.flight,position h a,position h k,ih k] at c
    rw [position g a,Cascade.arrive,Cascade.flight,position g a,position g k] at d
    exact Cascade.unique c d

theorem fixedKey (e : ∀j,j<i → w j=z j) : key i w=key i z := by
  rw [key,key,same e]

theorem current (h : installed x s n w q) (l : 2≤n)
    (a : i≤n) (d : s+interval i≤t) (p : t%4=3) :
    Cascade.command x s t i=view (record x t) i := by
  let r := s+(t-s-interval i)
  have b : s≤r := Nat.le_add_right _ _
  have c : r+interval i=t := by unfold r;omega
  have f : r%4=3%4 := by have u := Cascade.fourth i;omega
  have g : installed x r n (record x r) (ray x r (tap n)) := renewed h _
  obtain ⟨v,m⟩ := invert (slice h a) r b
  rw [show r+Strip.Head.Train.Compare.Order.Bridge.Bank.span i=t from c] at v m
  have e : adjustment r (interval i) i (record x r)=adjustment 3 (interval i) i (record x t) := by
    rw [offsetClock f]
    apply same
    intro j y
    have k : tap j<tap i := taller defect y
    exact (m _ (by omega)).symm
  have y := early g l (Nat.le_refl (interval i)) a
  rw [c] at y
  rw [Cascade.command,referred h g l a,position h a,y,
    Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.simultaneous g a]
  change (ray x r (tap i) ^^ adjustment r (interval i) i (record x r))=
    (ray x t (tap i) ^^ !adjustment 3 (interval i) i (record x t))
  rw [e,v]
  exact (show ∀a b : Bool,(a ^^ b)=((!a) ^^ !b) by decide) _ _

end Rule30.WriteChain.Select.Bank.Dispatch
