import Rule30.CouplerStripeSelectBankResponseDecode

/-! A readout that keeps only the change from each present
bit to its first outgoing command distinguishes every loaded bit at
every higher rank. The guard and input recover the western field. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap beyond)
open Cascade (index wake settledAt)
attribute [local irreducible] Carrier.ray

def bit (x : Row) (s m u : Nat) := changed x (index x s m) (interval m) (s+u)

def ready (x y : Row) (s t m : Nat) :=
  max (settledAt x s m-s) (settledAt y t m-t)

variable {x y : Row} {s t n m u : Nat} {w v : Word} {q b : Bool}

theorem live (h : installed x s n w q) (m : Nat) :
    Live x (wake x s m) (index x s m) (interval m) := by
  refine ⟨(Quartet.newEngine h m).source,?_,
    Strip.Head.Train.Compare.Order.Bridge.Bank.lapse _,Cascade.fourth _⟩
  intro r l
  exact (Strip.Head.Train.Compare.Order.Bridge.Bank.active h m r (by unfold wake at l;omega)).lower

theorem identify (h : installed x s n w q) (g : installed y t n v b) (a : n<m)
    (l : ready x y s t m≤u)
    (e : ∀i,u≤i → i<u+interval m → bit x s m i=bit y t m i) :
    index x s m=index y t m ∧ Quartet.Same n w v q b := by
  unfold ready settledAt at l
  obtain ⟨_,_,_,f⟩ := line (live h m) (live g m)
    (s:=s) (t:=t) (u:=u) (by omega) (by omega) e
  have i : tap n<index x s m := beyond h a
  have j : tap n<index y t m := beyond g a
  obtain ⟨k,z⟩ := f.unique h g (by omega) (by omega)
  exact ⟨by omega,z⟩

theorem separates (h : installed x s n w q) (g : installed y t n v b) (a : n<m)
    (l : ready x y s t m≤u) (e : ¬Quartet.Same n w v q b) :
    ∃i,u≤i ∧ i<u+interval m ∧ bit x s m i≠bit y t m i := by
  apply Classical.byContradiction
  intro bad
  exact e (identify h g a l
    (fun i c d => Classical.byContradiction (fun f => bad ⟨i,c,d,f⟩))).2

end Rule30.WriteChain.Select.Bank.Response
