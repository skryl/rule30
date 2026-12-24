import Rule30.CouplerStripeQuartetSignalOrbit
import Rule30.CouplerStripeQuartetSignalAddress

/-! A late target XOR that remains fixed decodes the entire western
prefix by the ordinary local rule, even for different tap addresses. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)

variable {d : Data} {x y : Row} {s t a b P m n : Nat} {k l : Int}
    {w z : Nat → Bool} {q r : Bool}

theorem echo (c : d.Known) (p : Ranked d)
    (h : Engine x a k P) (g : Engine y b l P)
    (u : a+setupTime P≤s+m) (v : b+setupTime P≤t+m)
    (e : Bool) (j : ∀i,m≤i → (reg x k s i ^^ reg y l t i)=e) :
    Prefix x y s t k l m := by
  have seen (i : Nat) :
      (output (sample x k (s+m) i) ^^ output (sample y l (t+m) i))=e := by
    rw [sample,sample,visible,visible]
    have f := j (m+i+1) (by omega)
    unfold reg at f
    rwa [←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc t,←Nat.add_assoc t] at f
  have w := decode (driven h u) (driven g v) (by have z := h.residue;omega)
    (by have z := h.residue;omega) c p e seen
  constructor
  · intro i a
    have f := w (i-m)
    unfold input at f
    rwa [show s+m+(i-m)=s+i by omega,show t+m+(i-m)=t+i by omega] at f
  intro i a
  rw [h.source.zero _ (by omega),g.source.zero _ (by omega)]

theorem recurring (h : Engine x a k P) (u : a+setupTime P≤s+m) :
    Cycle (reg x k s) m (2*P) := by
  intro i f
  unfold reg
  rw [←Nat.add_assoc,h.source.targetPeriod h.residue (by unfold setupTime at u;omega)]

theorem compare (c : d.Known) (p : Ranked d)
    (h : Engine x a k P) (g : Engine y b l P)
    (u : a+setupTime P≤s+m) (v : b+setupTime P≤t+m)
    (f : installed x s n w q) (o : installed y t n z r)
    (i : ↑(tap n)≤k) (j : ↑(tap n)≤l)
    (diff : ¬(k=l ∧ Same n w z q r)) :
    Responds (reg x k s) (reg y l t) m (2*P) := by
  have varied : Varies (reg x k s) (reg y l t) := by
    intro h0 e a0
    have a := echo c p h g (m:=m+h0) (s:=s) (t:=t) (by omega) (by omega) e
      (fun i b => a0 i (by omega))
    exact diff (a.unique f o i j)
  exact varied.responds (recurring h u) (recurring g v) (by have z := h.residue;omega)

end Rule30.WriteChain.Quartet.Signal
