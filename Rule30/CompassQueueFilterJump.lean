import Rule30.CompassQueueFilterSight
import Rule30.CompassQueueAlarmEdge

/-!
Verify a power-of-two jump on a bounded number of right-moving
diagonals. No assertion that the strip returns is needed. The kernel
checks the initial bit, every transition and the final bit in each
temporal column. Sites to the left of the strip are unconstrained.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter.Jump
open Ruler (frame)
open Plan.Packed (ones)
open Quad.Compact (Suffix)

/-- A proposed temporal column from the high end, padded by two
all-zero columns at indices 0 and 1. -/
def bits (k w x : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | j+2 =>
    let d := ((bits k w x (j+1) ||| bits k w x j) <<< 1)
    Alarm.integrate (ones (2^k+1))
      (d ||| if x.testBit (w-1-j) then 1 else 0) (k+1)

def localCheck (k w x y j : Nat) :=
  let z := bits k w x (j+2)
  let f := z ^^^ (bits k w x (j+1) ||| bits k w x j)
  (((z ^^^ (f <<< 1)) &&& ones (2^k+1)) == (if x.testBit (w-1-j) then 1 else 0)) &&
  (z.testBit (2^k) == y.testBit (w-1-j))

def tests (k w x y : Nat) : Nat → Bool
  | 0 => true
  | j+1 => localCheck k w x y j && tests k w x y j

variable {k w x y : Nat} {a : Int} {row : Row}

theorem checked (ok : tests k w x y w = true) (j : Nat) (hj : j<w) :
    (bits k w x (j+2)).testBit 0 = x.testBit (w-1-j) ∧
    (bits k w x (j+2)).testBit (2^k) = y.testBit (w-1-j) ∧
    ∀ t<2^k, (bits k w x (j+2)).testBit (t+1) =
      ((bits k w x (j+2)).testBit t ^^
      ((bits k w x (j+1)).testBit t || (bits k w x j).testBit t)) := by
  have every (n : Nat) (h : tests k w x y n=true) (hu : j<n) :
      localCheck k w x y j=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [tests,Bool.and_eq_true] at h
      by_cases e : j=n
      · exact e.symm ▸ h.1
      exact ih h.2 (by omega)
  have eq := every w ok hj
  simp only [localCheck,Bool.and_eq_true,beq_iff_eq] at eq
  refine ⟨?_,eq.2,?_⟩
  · have h := congrArg (fun z => Nat.testBit z 0) eq.1
    dsimp only at h
    rw [Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true (Nat.zero_lt_succ _),Bool.and_true,
      Nat.testBit_xor,Nat.testBit_shiftLeft,decide_eq_false (by decide),Bool.false_and] at h
    cases e : x.testBit (w-1-j) <;>
      simpa [e,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft] using h
  intro t ht
  have h := congrArg (fun z => Nat.testBit z (t+1)) eq.1
  dsimp only at h
  have low : (if x.testBit (w-1-j) then 1 else 0 : Nat).testBit (t+1)=false := by
    apply Nat.testBit_lt_two_pow
    have d := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t+1 by omega)
    split <;> omega
  rw [Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true (by omega),Bool.and_true,
    low,Nat.testBit_xor,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel,Nat.testBit_xor,Nat.testBit_or] at h
  simpa using h

private theorem dark (r : Suffix row a x) (hx : x<2^w) (t : Nat)
    (i : Int) (hi : a+↑w≤i) : frame row t i = false := by
  have h : ∀ j>a+↑w-1, row j=false := by
    intro j hj
    have e := r (j-a).toNat
    rw [show a+↑(j-a).toNat=j by omega] at e
    rw [←e]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (Pulse.dark h t).2 i (by omega)

private theorem cell (r : Suffix row a x) (hx : x<2^w)
    (ok : tests k w x y w=true) (t : Nat) (ht : t≤2^k) (n : Nat) (hn : n≤w+1) :
    frame row t (a+↑w+1-↑n) = (bits k w x n).testBit t := by
  induction t generalizing n with
  | zero =>
    by_cases small : n<2
    · rw [dark r hx _ _ (by omega)]
      rcases show n=0 ∨ n=1 by omega with rfl|rfl <;> simp [bits]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
    rw [Nat.add_comm 2 j,(checked ok j (by omega)).1,r,Ruler.origin]
    congr 1
    omega
  | succ t ih =>
    by_cases small : n<2
    · rw [dark r hx _ _ (by omega)]
      rcases show n=0 ∨ n=1 by omega with rfl|rfl <;> simp [bits]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
    have tick (i : Int) : frame row (t+1) i =
        (frame row t i ^^ (frame row t (i+1) || frame row t (i+2))) := by
      simp only [frame,run,Rule30.step,localRule]
      rw [show i+↑(t+1)-1=i+↑t by omega,show i+↑(t+1)+1=i+2+↑t by omega,
        show i+↑(t+1)=i+1+↑t by omega]
    rw [Nat.add_comm 2 j,tick,(checked ok j (by omega)).2.2 _ (by omega),
      show a+↑w+1-↑(j+2)+1=a+↑w+1-↑(j+1) by omega,
      show a+↑w+1-↑(j+2)+2=a+↑w+1-↑j by omega,
      ih (by omega) _ (by omega),ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

theorem sound (r : Suffix row a x) (hx : x<2^w) (hy : y<2^w)
    (ok : tests k w x y w=true) : Suffix (frame row (2^k)) a y := by
  intro i
  by_cases lo : i<w
  · let j := w-1-i
    have usingBits := cell r hx ok (2^k) (Nat.le_refl _) (j+2) (by unfold j; omega)
    rw [(checked ok j (by unfold j;omega)).2.1,
      show w-1-j=i by unfold j;omega,
      show a+↑w+1-↑(j+2)=a+i by unfold j;omega] at usingBits
    exact usingBits.symm
  rw [dark r hx _ _ (by omega)]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Filter.Jump
