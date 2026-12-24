import Rule30.CouplerStripeSelectRearmEcho

/-! A command (b,1) uses P=1 and Q=0. Six ticks later
the same western receiver is ready again. The output pair holds
the next command at those same two west-moving addresses. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
open Switch.Register (right west)
open Carrier (ray Agree)
open Plan.Packed (pack pack_bit)

structure Armed (x : Row) (f b : Bool) : Prop where
  held : Agree (-1) x (wall f)
  control : Command x 0 b

def constant (f : Bool) : Record := ⟨true,false,f⟩

def cone (f b : Bool) (u : Nat) :=
  pack (fun i =>
    if i<12 then wall f (-12+↑i)
    else if i=12 then b else if i=13 then true else u.testBit (i-14)) 19

theorem table (f b : Bool) (v : Fin 32) :
    (evolve (cone f b v.val) 6)%2^7=output (constant f) b := by
  decide +revert +kernel

variable {x : Row} {f b : Bool}

theorem Armed.pattern (h : Armed x f b) : mark x 0 f := by
  intro k u
  rw [h.held _ (by omega),marked f k u]

theorem Armed.memory (h : Armed x f b) : x (-10)=true ∧ x (-6)=false := by
  rw [h.held _ (by decide),h.held _ (by decide)]
  exact literal f

def tail (x : Row) := pack (fun j => x (2+↑j)) 5

theorem Armed.input (h : Armed x f b) : Match x (-12) (cone f b (tail x)) 19 := by
  intro i l
  rw [cone,pack_bit,decide_eq_true l,Bool.true_and]
  split
  · rw [h.held _ (by omega)]
  split
  · rw [show (-12:Int)+↑i=0 by omega,h.control.1]
  split
  · rw [show (-12:Int)+↑i=0+1 by omega,h.control.2]
  rw [tail,pack_bit,decide_eq_true (by omega),Bool.true_and,
    show (-12:Int)+↑i=2+↑(i-14:Nat) by omega]

theorem Armed.action (h : Armed x f b) :
    Match (ray x 6) 0 (output (constant f) b) 7 := by
  intro k l
  have e := sound h.input 6 k (by omega)
  rw [west,show (-12:Int)+↑k+2*↑(6:Nat)=0+↑k by omega] at e
  have a := table f b ⟨tail x,Plan.Packed.pack_lt _ _⟩
  rw [←a,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact e

theorem send (f b : Bool) : emit (constant f) b=(b ^^ f) := by
  decide +revert +kernel

theorem Armed.again (h : Armed x f b) : Armed (ray x 6) f (b ^^ f) := by
  constructor
  · intro j l
    rw [h.held.after 6 j l,cycle f _ l]
  obtain ⟨a,c,_⟩ := result (constant f) b
  have d := (h.action 0 (by decide)).trans a
  rw [send,Int.natCast_zero,Int.add_zero] at d
  exact ⟨d,(h.action 1 (by decide)).trans c⟩

theorem Armed.answers (h : Armed x f b) : Window (ray x 6) 0 (!b) (!b) := by
  have e := result (constant f) b
  rw [show left (constant f) b=(!b) by cases b <;> rfl,
    show other (constant f) b=(!b) by cases b <;> rfl] at e
  obtain ⟨_,_,d,e,g,v,w⟩ := e
  exact ⟨(h.action 2 (by decide)).trans d,(h.action 3 (by decide)).trans e,
    (h.action 4 (by decide)).trans g,(h.action 5 (by decide)).trans v,
    (h.action 6 (by decide)).trans w⟩

end Rule30.WriteChain.Select.Rearm
