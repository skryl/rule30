import Rule30.CompassQueueBinaryDrift

/-! Retiming every genuine launch while preserving the header and any
fixed number of raw data rays, even as the rank grows. The initial
shift uses only the original initial age, never a command trace. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Synchrony
open Fast (Clock)
open Pulse (Word)
open Ruler (frame)

variable (c : Clock) (h a : Nat)

/-- Choose a slowdown of 1 mod 2^(h+1) to retain h data ranks. -/
def padding := 2^(h+1)*a
def factor := 1+padding h a
def advance := padding h a*c.E

theorem odd : factor h a%2=1 := by
  rw [factor,padding,Nat.pow_succ',Nat.mul_assoc]
  omega

theorem moved (u j : Nat) :
    Rightmost (c.row (u+factor h a*2^j)) (c.row u) (c.tap j) := by
  rw [Nat.mul_comm (factor h a)]
  refine ⟨?_,c.periodic u j _⟩
  rw [c.stride,decide_eq_true (odd h a),Bool.xor_true]
  simp

def clock : Clock where
  x := c.row (advance c h a)
  d := c.d
  P := c.P*factor h a
  E := c.E
  B := c.distance
  H i l := by
    rw [←c.add]
    exact (c.fixed _ i l).trans (c.fixed _ i l).symm
  L j := by
    rw [Nat.mul_assoc,←c.add]
    exact (moved c h a _ j).1

theorem row (n : Nat) :
    (clock c h a).row n=c.row (advance c h a+factor h a*n) := by
  rw [Clock.row,c.add]
  change frame _ (c.P*factor h a*n)=_
  rw [Nat.mul_assoc];rfl

theorem tap (j : Nat) : (clock c h a).tap j=c.tap j := by
  apply Rightmost.unique ((clock c h a).change j)
  rw [row]
  exact moved c h a _ _

theorem loaded {prog : CTS.Program} (g : Loaded c prog) : Loaded (clock c h a) prog := by
  apply Eq.trans _ g
  unfold table
  apply congrArg List.ofFn
  funext i
  exact c.fixed (advance c h a) (c.d+↑i.val) (by omega)

theorem atAge (n : Nat) :
    (clock c h a).row n=c.row (n+padding h a*(c.E+n)) := by
  rw [row,advance,factor,Nat.add_mul,Nat.one_mul,Nat.mul_add]
  exact congrArg c.row (Nat.add_left_comm ..)


variable {c} {k n : Nat} {w : Word}

/-- More than just the queried bits are copied. The entire half-line
above the next rank is identical. -/
theorem ray (e : c.E+n=age k w) (i : Int) (l : c.tap (k+(h+1))<i) :
    (clock c h a).row n i=c.row n i := by
  rw [atAge,e,age,padding]
  have d : 2^(h+1)*a*(2^k*(2*body w+5))=2^(k+(h+1))*(a*(2*body w+5)) := by
    rw [Nat.pow_add 2 k,←Nat.mul_assoc (2^(h+1)*a),Nat.mul_comm _ (2^k)]
    simp only [Nat.mul_assoc]
  rw [d]
  exact c.periodic _ _ _ i l

theorem retained (e : c.E+n=age k w) (r : Nat) (l : r≤k+h) :
    (clock c h a).row n ((clock c h a).tap r)=c.row n (c.tap r) := by
  rw [tap]
  exact ray h a e _ (c.decreasing (by omega))

theorem continuing (e : c.E+n=age k w) (s : Nat) (i : Int) (l : c.tap (k+(h+1))<i) :
    frame ((clock c h a).row n) s i=frame (c.row n) s i := by
  exact Ruler.same (a:=i) (fun j g => ray h a e _ (by omega)) s _ (Int.le_refl _)

variable (B : Nat)

/-- Find a multiplier for any odd period B by repeatedly halving a
residue modulo B. The answer never needs a tag-machine simulation. -/
def coef : Nat → Nat
  | 0 => B-1
  | j+1 =>
      let x := coef j
      if x%2=0 then x/2 else (x+B)/2

theorem divisible (o : B%2=1) (j : Nat) : B ∣ 1+2^j*coef B j := by
  induction j with
  | zero =>
    rw [coef,Nat.pow_zero,Nat.one_mul,show 1+(B-1)=B by omega]
    exact Nat.dvd_refl _
  | succ j ih =>
    rw [coef,Nat.pow_succ,Nat.mul_assoc]
    split
    · rw [show 2*(coef B j/2)=coef B j by omega]
      exact ih
    rw [show 2*((coef B j+B)/2)=coef B j+B by omega,Nat.mul_add,←Nat.add_assoc]
    exact Nat.dvd_add ih (Nat.dvd_mul_left ..)

abbrev aligned := clock c h (coef B (h+1))

theorem alignedPeriod (o : B%2=1) (n : Nat) :
    B ∣ (aligned (c:=c) h B).P*n :=
  Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (divisible B o (h+1)) _) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Synchrony
