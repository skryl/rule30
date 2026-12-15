import Rule30.ForwardLoomSieveSignal

/-! The moving-frame period-101 stock supplies the changes
at all dyadic scales needed by a Fast.Queue clock. -/
namespace Rule30.ForwardLoom.Sieve.Gate
open HiddenTile
open Rotor.Front.Pair.Compass (bit stock)
open Ruler (frame)

def Left (x : Row) := ∀ i<0,x i=bit i

def seek (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if bit (↑(j+1)+↑i)≠bit (j+1) then j+1 else seek i j

def shift (t : Nat) := seek (11*t%101) 5
def witness (t : Nat) : Int := ↑(shift t)-202*(↑t+1)

theorem small (i : Fin 101) :
    seek i 5≤5 ∧ (i.val≠0 → bit (↑(seek i 5)+↑i.val)≠bit (seek i 5)) := by
  decide +revert +kernel

theorem stride (r : Nat) : 11*2^r%101≠0 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem behind (t : Nat) : witness t+2*↑t<0 := by
  have g := small ⟨11*t%101,by omega⟩
  unfold witness shift
  dsimp only at g
  omega

theorem Left.run (x : Row) (h : Left x) (t : Nat) (i : Int) (l : i+2*↑t<0) :
    frame x t i=stock t (i-95) := by
  induction t generalizing i with
  | zero =>
    rw [Ruler.origin,h _ (by omega),stock]
    exact bit.same (by omega)
  | succ t ih =>
    rw [advance,ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),
      stock.next,show i+1-95=i-95+1 by omega,show i+2-95=i-95+2 by omega]
    rfl

theorem Left.changes {x : Row} (h : Left x) (r : Nat) :
    frame x (2^r) (witness (2^r))≠x (witness (2^r)) := by
  have z := behind (2^r)
  rw [Left.run x h _ _ z,h _ (by have := Int.ofNat_nonneg (2^r);omega),stock]
  have e := (small ⟨11*2^r%101,by omega⟩).2 (stride r)
  change bit (↑(shift (2^r))+↑(11*2^r%101:Nat))≠bit (shift (2^r)) at e
  rw [bit.same (j:=↑(shift (2^r))+↑(11*2^r%101:Nat)) (by unfold witness;omega),
    bit.same (i:=witness (2^r)) (j:=shift (2^r)) (by unfold witness;omega)]
  exact e

end Rule30.ForwardLoom.Sieve.Gate
