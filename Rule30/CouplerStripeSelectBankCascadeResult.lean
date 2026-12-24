import Rule30.CouplerStripeSelectBankCascadeWindows

/-! A finite patch and one literal input bit launch an
unbounded sequence of physical first returns. At each rank there
are arbitrarily late groups realizing all four operand pairs, and
fixed odd tables for the net updates. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word parity essential)
attribute [local irreducible] Carrier.ray first leave index Relay.handoff

variable {x : Row} {s t n : Nat} {f : Nat → Bool}

theorem compiled (xs : List Op) (a b z : Bool) :
    Loaded (Relay.build xs a b z) (Relay.handoff xs) :=
  ⟨_,_,Relay.initial _ _ _ _⟩

theorem input (xs : List Op) (a b z : Bool) (k : Nat) :
    let x := Relay.build xs a b z
    let s := Relay.handoff xs
    let t := Relay.startAt xs+31+32*k
    Start x s t ∧ command x s t 0=a ∧ command x s t 1=Relay.carry a b ∧
      command x s t 2=Relay.answer a b (Gate.follow xs z) ∧
      bias x s t 0=false ∧ bias x s t 1=false := by
  have h := compiled xs a b z
  have r := Relay.computed xs a b z k
  have e := (Relay.alignedStart xs).1
  obtain ⟨u,v,w⟩ := read h r
  exact ⟨⟨by omega,r.trigger⟩,u,v,w,cleanFlights h r⟩

theorem arrivalGroups (h : Loaded x s) (a : Start x s t) (l : settledAt x s (n+1)≤t) :
    ∃u,t≤u ∧ u<t+interval n ∧ Start x s u ∧ Four x s u n (atArrival x s n) ∧
      ∃i,i<duration x s u n ∧
        Relay.feed x (arrive x s u n+i) (index x s (n+1))≠
        Relay.feed x (arrive x s u n+interval n+i) (index x s (n+1)) := by
  obtain ⟨u,b,c,p,w,e⟩ := throughout h (priorFlip h n) a l
  exact ⟨u,b,c,p,w,differentPulse h (Nat.le_trans l b) e⟩

theorem emissionGroups (h : Loaded x s) (a : Start x s t) (l : settledAt x s (n+1)≤t) :
    ∃u,t≤u ∧ u<t+interval n ∧ Start x s u ∧ Four x s u n (outgoing x s (n+1)) := by
  obtain ⟨u,b,c,p,w,_⟩ := throughout h (issuedFlip h (n+1)) a l
  exact ⟨u,b,c,p,w⟩

structure Law (x : Row) (s n : Nat) (f : Nat → Bool) : Prop where
  all : parity n (table x s n f)=true
  depends : ∀i,i<n → essential n i (table x s n f)
  step : ∀u,Start x s u → settledAt x s n≤u →
    f (u+4)=(f u ^^ table x s n f (issued x s u))
  free : ∀t,Start x s t → settledAt x s n≤t → ∀w : Word,∀r : Bool,
    ∃u,t≤u ∧ u<t+interval (n+1) ∧ Start x s u ∧
      (∀i,i<n → issued x s u i=w i) ∧ f u=r ∧ f (u+4)=(r ^^ table x s n f w)

theorem law (h : Loaded x s) (d : Flips x s n f) : Law x s n f := by
  refine ⟨odd d,uses d,fun _ a l => applyTable h d l (phase h a),?_⟩
  intro t a l w r
  obtain ⟨u,b,c,k,z⟩ := independent h d l (phase h a) w r
  exact ⟨u,b,c,root h (Nat.le_trans a.late b) k,z⟩

theorem cascade (h : Loaded x s) (n : Nat) :
    Law x s n (outgoing x s n) ∧ Law x s (n+1) (atArrival x s n) :=
  ⟨law h (issuedFlip h n),law h (priorFlip h n)⟩

theorem unbounded (h : Loaded x s) (n b : Nat) :
    ∃t,b≤t ∧ Start x s t ∧ Four x s t n (atArrival x s n) ∧
      ∃v,b≤v ∧ Start x s v ∧ Four x s v n (outgoing x s (n+1)) := by
  let u := base x s (n+1)+4*b
  obtain ⟨l,m,p⟩ := started x s (n+1)
  have a : Start x s u := root h (by unfold u;omega) (by unfold u;omega)
  have k : settledAt x s (n+1)≤u := by unfold u;omega
  obtain ⟨t,b₁,_,p₁,w₁,_⟩ := arrivalGroups h a k
  obtain ⟨v,b₂,_,p₂,w₂⟩ := emissionGroups h a k
  have c : b≤u := by unfold u;omega
  exact ⟨t,Nat.le_trans c b₁,p₁,w₁,v,Nat.le_trans c b₂,p₂,w₂⟩

end Rule30.WriteChain.Select.Bank.Cascade
