import Rule30.TransitBurstLogic

/-!
A packed right suffix. Its initial ray is −r. The packed recurrence
proves statements about every ordinary Rule 30 row with that suffix.
-/
namespace Rule30.Transit.Burst
open Ruler (frame add origin)

def tick (w : Nat) := w ^^^ ((w >>> 1) ||| (w >>> 2))
def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => tick (evolve w n)

def clip (r w : Nat) : Row := fun j =>
  if j< -↑r then false else w.testBit (j+↑r).toNat

def Suffix (x : Row) (r w : Nat) := ∀ j≥ -↑r, x j=w.testBit (j+↑r).toNat

theorem start (r w : Nat) : Suffix (clip r w) r w :=
  fun _ hj => if_neg (by omega)

namespace Suffix
variable {x : Row} {r w : Nat} (h : Suffix x r w)
include h

theorem future (t : Nat) : Suffix (frame x t) r (evolve w t) := by
  intro j hj
  induction t generalizing j with
  | zero => rw [origin];exact h _ hj
  | succ n ih =>
    rw [add]
    change localRule (frame x n (j+1-1)) (frame x n (j+1))
      (frame x n (j+1+1))=_
    rw [localRule,Int.add_sub_cancel,ih _ hj,ih _ (by omega),ih _ (by omega),
      evolve,tick,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show (j+1+↑r).toNat=1+(j+↑r).toNat by omega,
      show (j+1+1+↑r).toNat=2+(j+↑r).toNat by omega]

theorem lower : Suffix x 0 (w >>> r) := by
  intro j hj
  rw [h _ (by omega),Nat.testBit_shiftRight,show (j+↑r).toNat=r+(j+↑(0:Nat)).toNat by omega]

theorem test (d : Nat) (le : d≤r) : x (-↑d)=w.testBit (r-d) := by
  rw [h _ (by omega),show (-↑d+↑r:Int).toNat=r-d by omega]

theorem code {y : Row} (a : Suffix y r w) : ∀ j≥ -↑r, x j=y j :=
  fun j hj => (h j hj).trans (a j hj).symm

theorem exact_word {q : Nat} (a : Suffix x r q) : w=q := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e := (h (↑j-↑r) (by omega)).symm.trans (a _ (by omega))
  simpa using e

theorem bounded {b : Nat} (small : w<2^(b+r)) {j : Int} (out : b≤j) : x j=false := by
  rw [h _ (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Suffix

def data (x : Row) (s : Bool) : Port := ⟨s,x 3,x 2,x 1,x 0⟩

/-- The two-tick nonlinear gate. The three exterior cells supply the
two letters 1,2 in phase zero or 0,2 in phase one. -/
theorem gate (x : Row) (s : Bool)
    (a : x 4=false) (b : x 5= !s) (c : s=true → x 6=true) :
    data (frame x 2) (!s)=(data x s).step := by
  have g : ∀ s d e q v y : Bool, y= !s →
      let D := d ^^ y
      let E := e ^^ d
      let Q := q ^^ (e || d)
      let V := v ^^ (q || e)
      Port.mk (!s) (D ^^ true) (E ^^ true) (Q ^^ (E || D)) (V ^^ (Q || E)) =
        (Port.mk s d e q v).step := by decide +kernel
  have u : (x 5 || x 6)=true := by cases s <;> simp_all
  have next (y : Row) (j : Int) : frame y 1 j=(y j ^^ (y (j+1) || y (j+2))) := by
    simp [frame,run,step,localRule,show j+1+1=j+2 by omega]
  have p : frame x 1 4=true := by
    rw [next x 4,a,show (4:Int)+1=5 by decide,show (4:Int)+2=6 by decide,u];rfl
  have d : frame x 1 3=(x 3 ^^ x 5) := by
    rw [next x 3,show (3:Int)+1=4 by decide,a,Bool.false_or]
    rfl
  have e : frame x 1 2=(x 2 ^^ x 3) := by
    rw [next x 2,show (2:Int)+2=4 by decide,a,Bool.or_false];rfl
  change data (frame x (1+1)) (!s)=_
  rw [add]
  simp only [data,next (frame x 1),Int.reduceAdd,p,Bool.true_or,Bool.or_true,d,e,
    next x]
  exact g s (x 3) (x 2) (x 1) (x 0) (x 5) b

end Rule30.Transit.Burst
