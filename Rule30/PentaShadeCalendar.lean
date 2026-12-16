import Rule30.PentaShadeDate

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

open DoubleRelay.Bobbin.Track.Retry.Sparse (largest growth)

/-- A single pair of dates for the k-th command across all inputs of
length at most k. The only table parameter used is a bound on writes. -/
def cap (a k : Nat) := k+k+k*a
def span (a k : Nat) := 8^(cap a k)
def date (a k : Nat) (b : Bool) := 2^(rank k)*(2*span a k+b.toNat)

theorem before (q : Panel) (z : Word) (h : line p w k≠[]) (j : w.length≤k)
    (r : largest p≤n) :
    instant p q w z k < date n k false := by
  obtain ⟨a,b,_,d⟩ := Veil.layout p q w (loaded q w z) k (Veil.earlier_live p w k h)
  have c : (line p w k).length ≤ w.length+k*largest p := growth p w k
  rw [b] at d
  have e : 8^(k+(line p w k).length)≤span n k :=
    Nat.pow_le_pow_right (by decide) (by have := Nat.mul_le_mul_left k r;unfold cap;omega)
  have f : 8^k≤span n k := Nat.pow_le_pow_right (by decide) (by unfold cap;omega)
  have g : 8^w.length≤8^k := Nat.pow_le_pow_right (by decide) j
  have u := Veil.lengths w.length
  have v := Nat.mul_le_mul_right (2*span n k)
    (show 2 ≤ 2^rank k by rw [Veil.scale];have := Nat.pow_pos (n:=k) (by decide : 0<8);omega)
  rw [instant,alignment,Veil.readAt,a,date,Bool.toNat_false,Nat.add_zero,base]
  omega

theorem ordered (a k : Nat) : date a k false < date a k true := by
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  simp

theorem separated (a k : Nat) : date a k true < date a (k+1) false := by
  have u : 0<span a k := Nat.pow_pos (by decide)
  have l : span a k≤span a (k+1) := Nat.pow_le_pow_right (by decide)
    (by unfold cap;rw [Nat.succ_mul];omega)
  rw [date,date,Veil.scale,Veil.scale,Nat.pow_succ,Nat.mul_assoc 2 (8^k)]
  have a' := Nat.mul_lt_mul_of_pos_left
    (show 2*span a k+true.toNat < 8*(2*span a (k+1)+false.toNat) by
      simp only [Bool.toNat_true,Bool.toNat_false];omega) (show 0<2*8^k by
        exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  simpa only [Nat.mul_assoc] using a'

def sample (q : Panel) (x : Row) (a k : Nat) (b : Bool) :=
  q.after x (date a k b) (q.tap (rank k))

theorem recorded (q : Panel) (s a k : Nat) (b : Bool) :
    sample q (q.stream s) a k b=(carrier q s k ^^ b) := by
  rw [sample,date,q.clock,q.stride]
  have l : decide ((2*span a k+b.toNat)%2=1)=b := by cases b <;> simp
  rw [l];rfl

theorem reads (q : Panel) (z : Word) (a : Nat) (h : line p w k≠[]) :
    sample q (row q w z) a k (select p q w z k)=(line p w k).head?.getD false := by
  rw [row,recorded,bit q z h]

theorem other (q : Panel) (z : Word) (a : Nat) (h : line p w k≠[]) :
    sample q (row q w z) a k (!select p q w z k)=(!(line p w k).head?.getD false) := by
  rw [row,recorded,←bit q z h]
  cases carrier q (seed q w z) k <;> simp

theorem physical (q : Panel) (x : Row) (a k : Nat) (b : Bool) :
    sample q x a k b=run x (q.P*date a k b) (q.tap (rank k)+↑(q.P*date a k b)) := rfl

end Rule30.Penta.Shade
