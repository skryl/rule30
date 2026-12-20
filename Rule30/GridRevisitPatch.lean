import Rule30.GridRevisitOdometerCommands
import Rule30.Cascade

/-!
A finite nonzero patch reappears in the east-moving frame. Its
repetitions generate fresh memory strictly west of the entire initial
patch. All taps are on one ordinary orbit and the same sites recur
relative to the returning patch, independently of a read schedule.
-/
namespace Rule30.Grid.Revisit.Meter
open HiddenSpark (Digit)
open Ruler (frame)
open Ruler.Tapped.Flow (Digital)

structure Patch (x : Row) (l r : Int) : Prop where
  west : ∀i, i<l → x i=false
  east : ∀i, r<i → x i=false
  high : x r=true

namespace Patch
variable {x : Row} {l r : Int}

def width (l r : Int) := (r-l+1).toNat
def period (l r : Int) := 2^width l r

theorem repeats (h : Patch x l r) (t : Nat) (j : Int) (u : l≤j) :
    frame x (t+period l r) j=frame x t j := by
  have g := Cascade.prefix_period x r h.east (width l r) t (r-j) (by unfold width;omega)
  rw [Cascade.frame,Cascade.frame,show r+↑(t+2^width l r:Nat)-(r-j)=j+↑(t+2^width l r:Nat) by omega,
      show r+↑t-(r-j)=j+↑t by omega] at g
  exact g

theorem low (h : Patch x l r) : ∃i, x i=true ∧ ∀j,j<i → x j=false := by
  obtain ⟨i,a,b⟩ := exists_rightmost (x:=fun j => x (-j)) (y:=fun _ => false) (r:= -l)
      (by intro e;have g:=congrFun e (-r);simp [h.high] at g)
      (fun j v => h.west _ (by omega))
  dsimp only at a b
  refine ⟨-i,(by decide : ∀b : Bool,b≠false → b=true) _ a,?_⟩
  intro j v
  simpa only [Int.neg_neg] using b (-j) (by omega)

theorem moves (i : Int) (a : x i=true) (b : ∀j,j<i → x j=false) (t : Nat) :
    frame x t (i-2*↑t)=true ∧ ∀j,j<i-2*↑t → frame x t j=false := by
  induction t with
  | zero => simpa only [Ruler.origin,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using And.intro a b
  | succ t ih =>
    constructor
    · rw [HiddenTile.advance,ih.2 _ (by omega),ih.2 _ (by omega),
        show (i-2*↑(t+1:Nat)+2:Int)=i-2*↑t by omega,ih.1]
      rfl
    intro j u
    rw [HiddenTile.advance,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem different (h : Patch x l r) {t : Nat} (p : 0<t) : frame x t≠x := by
  obtain ⟨i,a,b⟩ := h.low
  intro e
  have g := (moves i a b t).1
  rw [e,b _ (by omega)] at g
  contradiction

structure Clock (x : Row) (l r : Int) (p : Nat) : Prop extends Patch x l r where
  positive : 0<p
  restore : ∀j,l≤j → frame x p j=x j

theorem clock (h : Patch x l r) : Clock x l r (period l r) := by
  refine ⟨h,Nat.two_pow_pos _,fun j u => ?_⟩
  simpa only [Nat.zero_add,Ruler.origin] using h.repeats 0 j u

namespace Clock
variable {p : Nat}

theorem returns (c : Clock x l r p) (n t : Nat) (j : Int) (u : l≤j) :
    frame x (p*n+t) j=frame x t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (p*n),Nat.add_assoc,Ruler.add,
        Ruler.same c.restore _ _ u,ih]

theorem existsRay (c : Clock x l r p) (i : Nat) :
    ∃j, j<l ∧ Digit x (p*2^i) j := by
  have b (j : Int) (g : l≤j) : frame x (p*2^i) j=x j := by
    simpa only [Nat.add_zero,Ruler.origin] using c.returns (2^i) 0 j g
  obtain ⟨j,a⟩ := exists_rightmost (r:=l-1)
    (c.toPatch.different (Nat.mul_pos c.positive (Nat.two_pow_pos i))) (fun k u => b k (by omega))
  exact ⟨j,Int.lt_of_not_ge (fun e => a.1 (b j e)),⟨a⟩⟩

noncomputable def ray (c : Clock x l r p) (i : Nat) := Classical.choose (c.existsRay i)

theorem fresh (c : Clock x l r p) (i : Nat) : c.ray i<l :=
  (Classical.choose_spec (c.existsRay i)).1

theorem digit (c : Clock x l r p) (i : Nat) : Digit x (p*2^i) (c.ray i) :=
  (Classical.choose_spec (c.existsRay i)).2

theorem farther (c : Clock x l r p) (i : Nat) : c.ray (i+1)<c.ray i := by
  apply Int.lt_of_not_ge
  intro e
  have g := (c.digit i).double 0 _ e
  rw [Nat.zero_add,Ruler.origin,show p*2^i+p*2^i=p*2^(i+1) by
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]] at g
  exact (c.digit (i+1)).edge.1 g

theorem beyond (c : Clock x l r p) (i : Nat) : c.ray i<l-↑i := by
  induction i with
  | zero => simpa using c.fresh 0
  | succ i ih => have := c.farther i;omega

noncomputable def bank (c : Clock x l r p) (t n i : Nat) := frame x (p*n+t) (c.ray i)

theorem digital (c : Clock x l r p) (t : Nat) : Digital (c.bank t) := by
  intro i n
  rw [bank,bank,Nat.mul_add,show p*n+p*2^i+t=p*n+t+p*2^i by omega]
  exact (c.digit i).flip _

theorem words (c : Clock x l r p) (t m : Nat) (w : Nat → Bool) :
    ∃k,k<2^m ∧ ∀d i,i<m → frame x (p*(k+2^m*d)+t) (c.ray i)=w i :=
  Transit.Lag.assign (c.digital t) m w

theorem nonlinear (c : Clock x l r p) (t : Nat) {a b n : Nat} (q : a<b) (e : b<n) :
    Transit.Lag.Gate (c.bank t) a b n := Transit.Lag.operation (c.digital t) q e

end Clock
end Patch
end Rule30.Grid.Revisit.Meter
