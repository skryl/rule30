import Rule30.WatchHeadCanalDiagonalExclude

/-! A 21-update witness for the local separation bound.
These are two initial rows, without a Queue or strobe assumption. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

open Watched.Control.Motion.Vault.Ray (hop_bit)

def seed (z : Nat) : Row := fun i => decide (0≤i) && z.testBit i.toNat
def image (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => hop (image z t)

theorem value (z t i : Nat) : frame (seed z) t i=(image z t).testBit i := by
  induction t generalizing i with
  | zero => simp [Ruler.origin,seed,image]
  | succ t ih =>
    rw [update,image,hop_bit,←Int.natCast_succ,
      show (↑i:Int)+2=↑(i+2:Nat) by omega,ih,ih,ih]

private theorem cert (z p : Nat)
    (h : ∀ k : Fin 22, (image z k.val).testBit 0=bit (↑p-40*↑k.val-2) ∧
      (image z k.val).testBit 1=bit (↑p-40*↑k.val-1)) :
    Track (seed z) 2 p 0 21 := by
  intro t _ u
  have w := h ⟨t,by omega⟩
  dsimp only at w
  change frame (seed z) t (↑(0:Nat))=bit (_+ -40*↑t-2) ∧
    frame (seed z) t (↑(1:Nat))=bit (_+ -40*↑t-1)
  rw [value,value,show (↑p:Int)+ -40*↑t=↑p-40*↑t by omega]
  exact w


theorem witness :
    Rightmost (seed 0x1604077) (seed 0x1604073) 2 ∧
    Track (seed 0x1604073) 2 44 0 21 ∧ Track (seed 0x1604077) 2 308 0 21 := by
  refine ⟨⟨by decide,?_⟩,cert _ 44 (by decide +kernel),cert _ 308 (by decide +kernel)⟩
  intro i l
  rw [seed,seed,show 0x1604077=0x1604073 ^^^ 2^2 by decide,
    Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (show ¬2=i.toNat by omega),Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
