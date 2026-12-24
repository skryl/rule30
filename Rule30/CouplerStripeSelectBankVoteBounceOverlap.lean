import Rule30.CouplerStripeSelectBankVoteBounceFlag

/-! A scan that is still running certifies a blank
prefix at its own launch. Two such prefixes cannot coexist
for longer than the gap between their launches. This uses
the westmost high of the original right-hand block. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Active (x : Row) (s t : Nat) := Emit x s ∧ s≤t ∧ Track.Live x s (t-s)

variable {x : Row} {s r u t d : Nat} {i : Int}

theorem active (h : Flag x t i) : ∃s,Active x s t ∧ i=2*↑s-↑t := by
  obtain ⟨s,u,rfl,rfl,g,z⟩ := h
  exact ⟨s,⟨g,by omega,by rw [Nat.add_sub_cancel_left];exact z⟩,by omega⟩

theorem prefixAt (h : Pivot.Enabled x) (f : Track.Live x s u) (l : d<u) :
    Shared (-2*↑d) (right x s) (Depth.base true) := by
  obtain ⟨k,b,_,g⟩ := Track.issue h f.1
  have e := (Track.alive h f.1 g.scan).mp f
  have y := Depth.nearSpot k b
  obtain ⟨n,p⟩ := (Pivot.decides h.state s f.1.1).mp f.1.2.1
  have q := Pivot.east (Pivot.atAsk h.state n)
  rw [←p] at q
  exact fun i v => Depth.halfLine g.scan.address q i (by omega)

theorem separation (h : Pivot.Enabled x) (a : Track.Live x s (t-s))
    (b : Track.Live x r (t-r)) (l : s<r) : t-r≤r-s := by
  by_cases z : t-r≤r-s
  · exact z
  let d := r-s
  have p := prefixAt h a (d:=d) (by unfold d;omega)
  have q := prefixAt h b (d:=d) (by unfold d;omega)
  have c := p.after d (-2*↑d) (Int.le_refl _)
  rw [←Switch.Register.add,show s+d=r by unfold d;omega,Depth.far,
    q _ (Int.le_refl _),Depth.origin _ _ (by unfold d;omega)] at c
  contradiction

theorem split (h : Pivot.Enabled x) (a : Active x s t)
    (b : Active x r t) (l : s<r) : s+s≤t ∧ t<r+r := by
  have p := doubled h a.1 b.1 l
  have v := b.2.1
  have y := (clock a.1).1
  have z := separation h a.2.2 b.2.2 l
  omega

end Rule30.WriteChain.Select.Bank.Vote.Bounce
