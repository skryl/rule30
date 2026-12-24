import Rule30.CouplerStripeForgeStart

/-! The four-tick preparation is a witness to the long-term
dynamics of the two-sided row. The pulse that undergoes the
arithmetic operation is on this very orbit, whose subsequent
interior spacing changes never terminate. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {i r d : Nat} {c e : Bool}

theorem shiftedRim (h : Rim x r) (u : d≤r) (p : d%2=0) :
    Rim (shift x d) (r-d) := by
  have v : (↑d:Int)%2=0 := by omega
  constructor
  · rw [shift,←evenStripe d _ v,show (↑d:Int)+↑(r-d:Nat)=↑r by omega]
    exact h.1
  intro j l
  rw [shift,h.2 _ (by omega),evenStripe _ _ v]

theorem shiftedMark (h : Mark x i c e) (u : d≤i) :
    Mark (shift x (2*↑d)) (i-d) c e := by
  constructor
  · intro j l
    rw [shift,h.1 _ (by omega),evenStripe _ _ (by omega)]
  dsimp only [shift]
  rw [show 2*(↑d:Int)+(2*↑(i-d:Nat)+1)=2*↑i+1 by omega,
    show 2*(↑d:Int)+(2*↑(i-d:Nat)+2)=2*↑i+2 by omega,
    show 2*(↑d:Int)+(2*↑(i-d:Nat)+3)=2*↑i+3 by omega,
    show 2*(↑d:Int)+(2*↑(i-d:Nat)+4)=2*↑i+4 by omega]
  exact h.2

theorem rim (n a b : Nat) :
    Rim (initial n a b) (endAt n a b+4-fixed b) := by
  have s := size n a b
  exact shiftedRim ((launched n a b).1.future 4) (by omega) s.2.2.1

theorem recurs (n a b k : Nat) :
    let x := initial n a b
    ∃t i m : Nat,k≤t ∧ k≤i ∧ 2*i+k<t ∧ k≤m ∧
      Mark (run x t) i true false ∧ Mark (run x (t+2)) i false false ∧
      Span (run x t) m ∧ Span (run x (t+2)) (m+2) ∧ ¬Span (run x (t+4)) (m+4) := by
  let d := (form (slot b)).pairs
  have p : fixed b=2*d := rfl
  obtain ⟨t,i,m,l,g,w,y,z,h⟩ := (launched n a b).recurs (k+2*d+4)
  have f := shiftedMark h (show d≤i by omega)
  have e : run (initial n a b) (t-4)=shift (run (plant n a b) t) (2*↑d) := by
    rw [initial,shifted,←run_add,show 4+(t-4)=t by omega,p,
      show (↑(2*d:Nat):Int)=2*↑d by omega]
  rw [←e] at f
  have s := size n a b
  obtain ⟨a1,a2,a3⟩ := f.feedback ((rim n a b).future _) (n:=m) (by omega)
  have v := f.relay.2.2.2.2 rfl
  obtain ⟨_,v2,v3⟩ := v.feedback (n:=m+2) (((rim n a b).future _).future 2) (by omega)
  refine ⟨t-4,i-d,m,by omega,by omega,by omega,by omega,f,?_⟩
  rw [show t-4+4=t-4+2+2 by omega,run_add _ (t-4+2),run_add _ (t-4)]
  exact ⟨v,a1,a3.mpr a2,fun j => Bool.false_ne_true (v2.symm.trans (v3.mp j))⟩

end Rule30.WriteChain.Forge
