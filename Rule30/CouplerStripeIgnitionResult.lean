import Rule30.CouplerStripeIgnitionRepeat

/-! On the unlimited carrier the OR output exactly separates
a bounded idle interface from an expanding, recoverable interface
with repeated conditional movement. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Active (v : Mode) (d q : Bool) : Prop where
  current : ∀t,Frame (run (field v d q) (4+t)) (edge v d q t) (data v d q t)
  unbounded : ∀k : Nat,∃m,∀t≥m,∀i w,Frame (run (field v d q) (4+t)) i w → k<w.length
  inverse : ∀t i w,Frame (run (field v d q) (4+t)) i w → ∀k : Nat,
    decode v w k=if look v d q+t≤k then some (d,q,t) else none
  control : ∀k : Nat,∃t,k+11≤t ∧ k≤edge v d q t ∧ 2*edge v d q t+k<t ∧
    k<(data v d q t).length ∧ Choice v d q t (route (data v d q t))

theorem ongoing (v : Mode) (d q : Bool) : Active v d q ↔ run (field v d q) 10 17=true := by
  constructor
  · intro h
    obtain ⟨t,l,_,_,_,p⟩ := h.control 0
    exact (decided v d q).mpr ⟨4+t,by omega,_,p.1.1⟩
  rw [signal]
  intro h
  refine ⟨picture v d q,growing h,?_,?_⟩
  · intro t i w p k
    rw [(p.unique (picture v d q t)).2,recover h]
  intro k
  obtain ⟨t,l,r,g,a,p,_⟩ := recurring (v:=v) h k
  exact ⟨t,by omega,r,g,a,act p⟩

theorem idle (v : Mode) (d q : Bool) : run (field v d q) 10 17=false ↔
    ∀t : Nat,(data v d q t).length≤1 ∧
    ∀j : Nat,¬Mark (run (field v d q) (4+t)) j true false := by
  constructor
  · rw [signal]
    intro h
    cases d <;> cases q <;> try contradiction
    intro t
    refine ⟨?_,silent v t⟩
    rcases quiet v t with e|e <;> rw [e] <;> decide
  intro h
  cases e : run (field v d q) 10 17 with
  | false => rfl
  | true =>
    obtain ⟨t,_,_,_,_,p⟩ := ((ongoing v d q).mpr e).control 0
    exact False.elim ((h t).2 _ p.1.1)

end Rule30.WriteChain.Ignition
