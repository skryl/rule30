import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnArc

/-!
The actual word exceeds every fixed width. At arbitrarily late times and far
inside the light cone, this same boundary makes both choices of the switch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {u : Text} {d o : Nat}

def Active (x : Row) (u : Text) (d o : Nat) :=
  (∀t, Envelope (Rule30.run x t) (location u o (d+t)) (WriteChain.Strip.evolve u (d+t))) ∧
  (∀k,∃m,∀t≥m,k<(WriteChain.Strip.evolve u (d+t)).length) ∧
  ∀k : Nat, ∃t : Nat, ∃a : Int, k≤t ∧ ↑k≤a ∧ a+↑k<↑t ∧
    Envelope (Rule30.run x t) (a-1) (WriteChain.Strip.evolve u (d+t)) ∧
    Switch x t a true ∧ Switch x (t+2) a false

theorem active (h : Ascent x u d o) (e : o%2=0) : Active x u d o := by
  have g := free h.root
  refine ⟨enclosing h e,?_,?_⟩
  · intro k
    obtain ⟨m,v⟩ := g.growing k
    exact ⟨m,fun t l => v _ (by omega)⟩
  intro k
  obtain ⟨v,l,p,z,_,q⟩ := g.recurs h.root.1 (k+d+o+3)
  let a := location u o v+1
  have eq : d+(v-d)=v := by omega
  have w := enclosing h e (v-d)
  rw [eq,show location u o v=a-1 by unfold a;omega] at w
  have f : a%2=0 := by unfold a location;omega
  have d' := double (command w f q) f
  refine ⟨v-d,a,by omega,?_,?_,by rw [eq];exact w,d'⟩ <;> unfold a location <;> omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
