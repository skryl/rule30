import Rule30.CouplerStripeSelectBankRelayRoute
import Rule30.CouplerStripeSelectBankRelayFamilies

/-! Every late pulse on the one trigger ray launches the
first transfer. Every eight successive pulses give all eight
input triples. There is no deadline in either assertion. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
open Carrier (ray)
open Rule30.WriteChain.Bank.ClockLoad (digits tick Three)

variable {x : Row} {s t u : Nat} {a b c : Bool}

theorem phase (g : Board x s) (l : s≤t) :
    feed x t 30=true ↔ t%4=3 := by
  have e := (g.clock _ l).1
  rw [←Carrier.add] at e
  have f : ray x (t+1) 30=(ray x t 30 ^^ decide (t%4=3)) := congrArg Prod.fst e
  rw [toggled (j:=30) g.low l,show (↑(30:Nat):Int)=30 by rfl,f,←Bool.xor_assoc,
    Bool.xor_self,Bool.false_xor,decide_eq_true_eq]

theorem returns (g : Board x s) (l : s≤u) (p : u%4=0)
    (f : digits (ray x u)=(a,b,c)) (k : Nat) :
    Route x (u+31+32*k) a b c := by
  apply route g (by omega)
  have d : (frame x u).1=(a,b,c) := f
  rw [literal g l p,d]
  exact exactProfile a b c

theorem every (g : Board x s) (l : s+31≤t) (d : feed x t 30=true) :
    ∃a b c,Route x t a b c := by
  have p := (phase g (by omega)).mp d
  obtain ⟨a,b,c,e⟩ : ∃a b c,digits (ray x (t-31))=(a,b,c) :=
    ⟨_,_,_,rfl⟩
  have z := returns g (u:=t-31) (by omega) (by omega) e 0
  rw [show t-31+31+32*0=t by omega] at z
  exact ⟨_,_,_,z⟩

theorem allWords (v : Three) (a b c : Bool) :
    ∃r : Fin 8, (sampleAt v (32+4*r.val)).1=(a,b,c) := by
  refine ⟨⟨(number (a,b,c)+8-number v)%8,by omega⟩,?_⟩
  rcases v with ⟨d,e,f⟩
  decide +revert +kernel

theorem eight (g : Board x s) (l : s≤u) (p : u%4=0) (a b c : Bool) :
    ∃r : Fin 8, Route x (u+31+4*r.val) a b c := by
  obtain ⟨r,f⟩ := allWords (frame x u).1 a b c
  have e : digits (ray x (u+(32+4*r.val)))=(a,b,c) :=
    (measures g l p _).trans f
  have q : feed x (u+31+4*r.val) 30=true := (phase g (by omega)).mpr (by omega)
  obtain ⟨d,y,z,w⟩ := every g (by omega) q
  have h := w.inputs
  rw [show u+31+4*r.val+1=u+(32+4*r.val) by omega,e] at h
  rcases Prod.mk.inj h with ⟨rfl,k⟩
  rcases Prod.mk.inj k with ⟨rfl,rfl⟩
  exact ⟨r,w⟩

end Rule30.WriteChain.Select.Bank.Relay
