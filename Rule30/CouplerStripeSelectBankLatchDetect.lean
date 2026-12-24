import Rule30.CouplerStripeSelectBankLatchDecode

/-! The action sequence identifies every installed bit at
every higher rank, regardless of the current storage value. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap beyond)
open Cascade (index wake settledAt)
attribute [local irreducible] Carrier.ray

def act (x : Row) (s m u : Nat) := action x (index x s m) (s+u)

variable {x y : Row} {s t n m u : Nat} {w v : Word} {q b : Bool}

theorem identify (h : installed x s n w q) (g : installed y t n v b) (a : n<m)
    (l : Response.ready x y s t m≤u)
    (e : ∀i,u≤i → i<u+interval m → act x s m i=act y t m i) :
    index x s m=index y t m ∧ Quartet.Same n w v q b := by
  unfold Response.ready settledAt at l
  have f := line (Response.live h m) (Response.live g m) (s:=s) (t:=t) (u:=u) (by omega) (by omega) e
  have i : tap n<index x s m := beyond h a
  have j : tap n<index y t m := beyond g a
  obtain ⟨k,z⟩ := f.unique h g (by omega) (by omega)
  exact ⟨by omega,z⟩

theorem separates (h : installed x s n w q) (g : installed y t n v b) (a : n<m)
    (l : Response.ready x y s t m≤u) (e : ¬Quartet.Same n w v q b) :
    ∃i,u≤i ∧ i<u+interval m ∧ act x s m i≠act y t m i := by
  apply Classical.byContradiction
  intro bad
  exact e (identify h g a l
    (fun i c d => Classical.byContradiction (fun f => bad ⟨i,c,d,f⟩))).2

end Rule30.WriteChain.Select.Bank.Latch
