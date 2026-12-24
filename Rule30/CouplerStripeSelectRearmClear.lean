import Rule30.CouplerStripeSelectRearmEcho

/-! Other instructions launch into a blank gap. The final
one emits the incoming address unchanged and has a different
six-tick preimage. Both facts exclude premature markers. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
open Code (Entry Has)

def last : Record := ⟨false,true,true⟩

theorem identical (b : Bool) : emit last b=b := by cases b <;> rfl

theorem wrong (f : Bool) :
    (evolve (word last) 58).testBit 2≠(tag f).testBit 10 := by
  decide +revert +kernel

variable {x : Row} {i : Int} {n : Nat} {r : Record} {b f : Bool}

theorem newBlock (h : Ready x i n r b) : nearby x (port i n)=0 := by
  apply quiet
  intro j l u
  have e := large n
  have g := h.loaded.blank 0 j (by unfold port at l;omega) (by omega)
  rwa [Switch.Register.start] at g

theorem absent (h : Ready x i n r b) (t : Nat) (v : t<delay n)
    (d : nearby (right x (delay n)) i=0 ∨
       nearby (right x (delay n)) i=122 ∧ r=last) :
    ¬mark (right x t) (port i n-2*↑t) f := by
  intro g
  have e := large n
  by_cases p : t<delay n-6
  · have high := seen g
    rw [h.loaded.blank _ _ (by unfold port;omega) (by omega)] at high
    contradiction
  let k := delay n-t
  have u : k≤6 := by unfold k;omega
  have z := g.next k u
  rw [←Switch.Register.add,show t+k=delay n by unfold k;omega,
    show port i n-2*↑t-2*↑k=i by unfold port k;omega] at z
  obtain ⟨a,c⟩ := shades f ⟨k,by omega⟩
  rcases d with y|⟨y,rfl⟩
  · exact a (z.symm.trans y)
  have m : k=0 ∨ k=6 := c.mp (z.symm.trans y)
  have q : t=delay n-6 := by unfold k at m;omega
  rw [q,show port i n-2*↑(delay n-6:Nat)=i+12 by unfold port;omega] at g
  have w := g 10 (by decide)
  rw [show i+12-20+↑(10:Nat)=i+↑(2:Nat) by omega,
    h.loaded.approach _ (by decide)] at w
  exact wrong f w

end Rule30.WriteChain.Select.Rearm
