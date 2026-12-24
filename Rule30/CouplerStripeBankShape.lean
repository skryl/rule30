import Rule30.CouplerStripeBankFeed

/-! The raw command templates are fixed words of 32 cells. Their packed constants are checked in the kernel, including all 62 cells of each initial light cone. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def preimage (d : Bool) : Nat := if d then 0x514514594514514 else 0x514514554514514
def bits (d : Bool) : Nat := if d then 0x8447cf60 else 0x6ba167b0

private theorem correct : ∀d : Bool,∀j : Fin 62,
    (preimage d).testBit j.val=
      if j.val=30+d.toNat then true else Duplex.carrier ↑j.val := by decide +kernel

private theorem fixed : ∀d : Bool,Packet.agree 32 (Packet.evolve (preimage d) 15) (bits d)=true :=
  by decide +kernel

theorem template (x : Row) (z : Int) (d : Bool) (p : (z-10)%6=0)
    (h : ∀i,z-30≤i → i≤z+31 → x i=if i=z+↑d.toNat then true else Dock.background i) :
    Packet.Has (ray x 15) (z-30) 32 (bits d) := by
  have g : Packet.Has x (z-30) 62 (preimage d) := by
    intro j l
    rw [h _ (by omega) (by omega)]
    have a := correct d ⟨j,l⟩
    dsimp only at a
    rw [a]
    by_cases e : j=30+d.toNat
    · rw [if_pos e,if_pos (by omega)]
    rw [if_neg e,if_neg (by omega),Dock.background,Stripe.offset,Duplex.carrier,Duplex.carrier]
    rw [show (z-30+↑j+ -10)%6=(↑j:Int)%6 by omega]
  have q := (g.after 15 (by decide : 32+2*15≤62)).replace (Nat.le_refl _) (fixed d)
  intro j l
  rw [q j l,ray,Stripe.offset]
  congr 1
  omega

end Rule30.WriteChain.Bank
