import Rule30.CouplerStripeForgeField

/-! After the four-tick preparation, the logical row has just
one short pulse on zeros opposite the western head. The moving
register has yet to grow. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

structure Seed (x : Row) (n a b : Nat) : Prop where
  western : Near x (empty b) (↑(origin (delay n a b))-1)
  pulse : ∀j : Int,1+↑(b%2:Nat)≤↑(origin (delay n a b))+j → j≤limit n →
    x (↑(origin (delay n a b))+j)=ray Counter.one (seedAge a) j

theorem position (n a b : Nat) :
    origin (delay n a b)=2*charge n a+origin b ∧
    delay n a b%2=b%2 := by
  have p := charged n a
  unfold origin delay
  omega

private theorem emptySlot (b : Nat) : empty (slot b).val=empty b := by
  have e : digit (slot b).val=digit b :=
    congrArg (fun k : Nat => decide (k=1)) (show (slot b).val%2=b%2 by
      unfold slot;dsimp;omega)
  funext j
  rw [empty,empty,e]

private theorem fromWest (n a b : Nat) (j : Int)
    (l : j<↑(origin (delay n a b))-16) :
    initial n a b j=empty b j := by
  rw [initial,shift,(left n a b).after 4 _ (by unfold center;omega),
    Forge.western,emptySlot,show (↑(fixed b):Int)+j-↑(base (slot b))=j by unfold fixed;omega]

private theorem fromEast (n a b : Nat) (j : Int)
    (l : -16≤j) (r : j≤limit n) :
    initial n a b (↑(origin (delay n a b))+j)=ray Counter.one (seedAge a) j := by
  have p := Duplex.shifted (rightSide n a b) 4 j (by omega) (by omega)
  rw [initial,shift,show (↑(fixed b):Int)+(↑(origin (delay n a b))+j)=
    ↑(center n a b)+j by unfold center;omega,p,front,eastern,
    show (digit a).toNat=seedAge a by
      unfold digit seedAge
      rcases show a%2=0 ∨ a%2=1 by omega with e|e <;> rw [e] <;> rfl]

theorem seed (n a b : Nat) : Seed (initial n a b) n a b := by
  have s := size n a b
  constructor
  · intro j l
    by_cases p : j<↑(origin (delay n a b))-16
    · exact fromWest n a b j p
    have h := fromEast n a b (j-↑(origin (delay n a b))) (by omega) (by omega)
    rw [show (↑(origin (delay n a b)):Int)+(j-↑(origin (delay n a b)))=j by omega,
      (Counter.root.after _).blank _ (by omega)] at h
    unfold center at s
    rw [h,empty,if_neg (by omega),if_neg (by omega)]
  intro j l r
  by_cases p : -16≤j
  · exact fromEast n a b _ p r
  rw [fromWest _ _ _ _ (by omega),empty,if_neg (by omega),
    (Counter.root.after _).blank _ (by omega)]
  split
  · simp [digit]
    omega
  rfl

end Rule30.WriteChain.Forge
