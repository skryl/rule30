import Rule30.CouplerStripeSelectBankVoteForkTime

/-! The selector is first read inverted, then overwritten on
its own moving address. The two subsequent transports preserve
the written value exactly. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
open Carrier (ray)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure History (x : Row) (n : Nat) (c : Bool) : Prop where
  read : Depth.Scan (right x (turn n)) true 3 true
  old : Depth.data (right x (turn n)) 3=(!c)
  pulse : ray (right x (turn n)) 7 7=c
  written : right x (turn n+7) (-7)=c
  arrival : right x (relay n+7) (-7)=c
  delivered : right x (relay n+9) (-7)=c
  received : right x (ask n) (-7)=c
  blank : ∀i : Int,-6≤i → i<0 → right x (ask n) i=false
  toInput : Depth.Carries (right x (turn n+7)) 3 4096 false
  throughGate : Depth.Carries (right x (relay n+7)) 3 2 false
  toMark : Depth.Carries (right x (relay n+9)) 3 4087 false

variable {x : Row} {c : Bool}

theorem history (h : Ready x c) (n : Nat) : History x n c := by
  obtain ⟨g,m⟩ := Triple.route (a:=false) (b:=true) (atTurn h n) (Or.inl rfl)
  have r : Depth.data (right x (turn n)) 3=(!c) := by simpa [Triple.target] using m
  have w := Depth.corrected g (Depth.eastern (Triple.through (atTurn h n))) (Or.inr (Or.inl rfl))
  have s : Depth.data (right (right x (turn n)) 7) 3=c := by
    rw [r,Bool.xor_true,Bool.not_not] at w
    exact w
  have d := s
  rw [←Switch.Register.add] at d
  have a := Triple.entry (pass h n)
  have e : right x (relay n+7) (-7)=c := (Triple.pins a).1.1
  have f : right x (relay n+9) (-7)=c := by
    have b := (Triple.restored a).1
    rw [←Switch.Register.add] at b
    simpa [Triple.target,Triple.Steps] using b
  obtain ⟨u,v⟩ := cells h n
  refine ⟨g,r,?_,d,e,f,u,v,?_,?_,?_⟩
  · have q := Depth.align (right x (turn n)) 3 4
    exact q.symm.trans s
  · apply Depth.retain
    rw [←Switch.Register.add,show turn n+7+4096=relay n+7 by unfold turn relay;omega,
      d,Bool.xor_false]
    exact e
  · apply Depth.retain
    rw [←Switch.Register.add,show relay n+7+2=relay n+9 by omega,Bool.xor_false]
    exact f.trans e.symm
  exact Triple.retained (pass h n)

end Rule30.WriteChain.Select.Bank.Vote.Fork
