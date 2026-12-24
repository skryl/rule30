import Rule30.CouplerStripeBridgeMachine

/-! Every one of the previous writes is essential as a logical
argument. The witnesses have identical current pins and differ in
exactly one position of the earlier history. They are ordinary
initial states, with no claim of a one-cell change at initialization. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem depends {i k n : Nat} (b : Nat) (l : k<width n) (u : i<k) (c : Bool) :
    ∃a d : Nat,∃p q : List Bool,
      let y := field n a b
      let z := field n d b
      a<2^(k+1) ∧ d<2^(k+1) ∧ p.length=i ∧ p.length+1+q.length=k ∧
      record y k=p++false::q ∧ record z k=p++true::q ∧
      pin y k=c ∧ pin z k=c ∧ before y k≠before z k ∧ result y k≠result z k := by
  obtain ⟨p,q,e,f,g⟩ := RawCounter.essential (odd (warm b l)) i u
  have len (r : Bool) : (p++r::q).length=k := by simp;omega
  obtain ⟨a,v,w,x,t,j⟩ := realize b l _ (len false) c
  obtain ⟨d,v',w',x',t',j'⟩ := realize b l _ (len true) c
  refine ⟨a,d,p,q,v,v',e,f,w,w',x,x',?_,?_⟩
  · rw [t,t']
    exact g
  rw [j,j']
  simpa using g

theorem entry (n a b : Nat) (j : Int) (l : j≤0) : field n a b j=stripe j := by
  have z := (Forge.fromRegister n a b).1.arrival.1.1
  rw [field,focus,Forge.shift,z _ (by unfold port;omega),Forge.evenStripe _ _ (by unfold port;omega)]

theorem same {k n : Nat} (a b : Nat) (l : k<width n) :
    Near (field n (a+2^k) b) (field n a b) (↑(Counter.tap k)+2) := by
  have t := active n a b
  have v := active n (a+2^k) b
  have q := embedded l
  have g := bounds n
  have h := warm b l
  intro j u
  by_cases w : j≤0
  · rw [entry _ _ _ j w,entry _ _ _ j w]
  have p := t.copy 0 (j-3) (by omega) (by omega)
  have r := v.copy 0 (j-3) (by omega) (by omega)
  have z : 3-(↑(0:Nat):Int)+(j-3)=j := by omega
  rw [z,run,Nat.add_zero] at p r
  rw [p,r,←Nat.add_assoc]
  exact ((Counter.clock k).prior.later (t:=base n b+a) (Nat.le_trans h (Nat.le_add_right _ _)))
    _ (by omega)

end Rule30.WriteChain.Bridge
