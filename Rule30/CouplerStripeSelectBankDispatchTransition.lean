import Rule30.CouplerStripeSelectBankDispatchDecode

/-! A single rule advances the emitted word on every
successive trigger pulse, at every loaded width and on every
continuation of the physical bank. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word relabel renewed)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (record)

attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index key update

variable {x : Row} {s t n i : Nat} {w v : Word} {q : Bool}

theorem raw (h : installed x s n w q) (l : s≤t) (p : t%4=3) (a : i≤n) :
    record x (t+4) i=relabel 3 4 (record x t) i := by
  have g : installed x t n (record x t) (ray x t (tap n)) := by
    have y := renewed h (t-s)
    rwa [Nat.add_sub_of_le l] at y
  have k := Strip.Head.Train.Compare.Order.Bridge.Bank.Projection.simultaneous g a 4
  rw [correctionClock (r:=3) p] at k
  exact k

theorem nextWord (h : installed x s n w q) (b : 2≤n) (a : i≤n)
    (l : s+interval i≤t) (p : t%4=3)
    (e : ∀j,j<i → Cascade.command x s t j=v j) :
    Cascade.command x s (t+4) i=(Cascade.command x s t i ^^ update i v) := by
  have c (j : Nat) (d : j<i) : v j=view (record x t) j := by
    have y := before (Nat.le_of_lt d)
    exact (e j d).symm.trans (current h b (by omega) (by omega) p)
  have k : key i (record x (t+4))=key i (relabel 3 4 (record x t)) :=
    fixedKey (fun _ d => raw h (by omega) p (by omega))
  rw [current h b a (t:=t+4) (by omega) (by omega),current h b a l p,applies c,
    view,view,k,raw h (by omega) p a,relabel,changeAt]
  exact (show ∀a b c d : Bool,((a ^^ c) ^^ d)=((a ^^ b) ^^ (b ^^ c ^^ d))
    by decide) _ _ _ _

theorem cycle (h : installed x s n w q) (b : 2≤n) (l : s+interval n≤t)
    (p : Cascade.Start x s t) :
    Cascade.Start x s (t+4) ∧ ∀i,i≤n →
      Cascade.command x s (t+4) i=
        (Cascade.command x s t i ^^ update i (Cascade.command x s t)) := by
  have g := loaded h b
  refine ⟨(Cascade.successive g p).1,?_⟩
  intro i a
  have m := before a
  exact nextWord h b a (by omega) (Cascade.phase g p) (fun _ _ => rfl)

end Rule30.WriteChain.Select.Bank.Dispatch
