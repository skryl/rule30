import Rule30.HiddenTileDifferenceClock

/-!
A length-only timing stripe. Its contact word immediately below
the last ray is 01000001 in outward order and then alternates.
The inverse computes the initial stripe from a duration alone.
-/
namespace Rule30.HiddenTile.Difference
open Ruler (frame)
open Station (prepend four)

def target (i : Nat) := decide (i=1 ∨ 7≤i ∧ i%2=1)

def ladder (t : Nat) (y : Nat → Bool) : Nat → Bool × Bool
  | 0 => ((clock false t%4).testBit 0, (clock false t%4).testBit 1)
  | i+1 => prepend (ladder t y i) (y i)

def rewind (t : Nat) : Nat → Nat → Bool
  | 0 => target
  | u+1 => fun i => (ladder t (rewind (t+1) u) (i+1)).1

def Lower (x : Row) (k n : Nat) :=
  ∀ i : Nat, x (gate k n-↑i-1)=rewind 0 (stop k n) i

theorem recover {x : Row} {j : Int} {t : Nat} {y : Nat → Bool}
    (c : Strip (frame x t) j 2 (clock false t%4))
    (h : ∀ i : Nat, frame x t (j-↑i-1)=(ladder t y (i+1)).1) (i : Nat) :
    frame x (t+1) (j-↑i-1)=y i := by
  have a := c 0 (by decide)
  have b := c 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at a b
  have g : (frame x t (j-↑i) || frame x t (j-↑i+1))=
      ((ladder t y i).1 || (ladder t y i).2) := by
    cases i with
    | zero => rw [Int.natCast_zero,Int.sub_zero,a,b];rfl
    | succ i =>
      rw [show j-↑(i+1)+1=j-↑i by omega,show j-↑(i+1)=j-↑i-1 by omega,h]
      have z : frame x t (j-↑i)=(ladder t y i).1 := by
        cases i with
        | zero => simpa only [Int.natCast_zero,Int.sub_zero] using a
        | succ i => rw [show j-↑(i+1)=j-↑i-1 by omega,h]
      rw [z]
      rfl
  rw [advance,show j-↑i-1+1=j-↑i by omega,show j-↑i-1+2=j-↑i+1 by omega,h,localRule,g]
  simp [ladder,prepend]

variable {x : Row} {w : List Bool} {k : Nat}

theorem trace (e : Calibrated x k w) (l : Lower x k w.length) (h : k≤w.count true)
    (t u : Nat) (eq : t+u=stop k w.length) :
    ∀ i : Nat, frame x t (gate k w.length-↑i-1)=rewind t u i := by
  induction t generalizing u with
  | zero =>
    rw [Ruler.origin,show u=stop k w.length by omega]
    exact l
  | succ t ih =>
    have z := ih (u+1) (by omega)
    exact recover (shield e h (by omega)) (y:=rewind (t+1) u) z

theorem strip (e : Calibrated x k w) (l : Lower x k w.length) (h : k≤w.count true) :
    Strip (frame x (stop k w.length)) (gate k w.length-18) 18 seed := by
  intro i hi
  have a := trace e l h (stop k w.length) 0 rfl (17-i)
  have g : ∀ i : Fin 18, target (17-i.val)=seed.testBit i.val := by decide +kernel
  rw [show gate k w.length-18+↑i=gate k w.length-↑(17-i)-1 by omega,a,rewind]
  exact g ⟨i,hi⟩

theorem initialStripe (e : Calibrated x k w) (l : Lower x k w.length) (h : k≤w.count true)
    (i : Int) (hi : i≤ -22) :
    run x (stop k w.length) i=decide (i%2=0) := by
  have a := trace e l h (stop k w.length) 0 rfl (-i-15).toNat
  rw [frame,gate,show -14-↑(stop k w.length)-↑(-i-15).toNat-1+↑(stop k w.length)=i by omega,
    rewind,target] at a
  rw [a]
  by_cases p : i%2=0
  · rw [decide_eq_true p,decide_eq_true (by omega)]
  rw [decide_eq_false p,decide_eq_false (by omega)]

theorem tail (t u i : Nat) (hi : 6+3*u≤i) :
    rewind t u i=decide ((i+u)%2=1) := by
  induction u generalizing i t with
  | zero =>
    rw [rewind,target,Nat.add_zero]
    by_cases e : i%2=1
    · rw [decide_eq_true e,decide_eq_true (by omega)]
    rw [decide_eq_false e,decide_eq_false (by omega)]
  | succ u ih =>
    let j := i-3
    have l : 6+3*u≤j := by unfold j;omega
    have h : i=j+3 := by unfold j;omega
    let y := rewind (t+1) u
    let b := decide ((j+u)%2=1)
    have a : y j=b := ih _ _ l
    have c : y (j+1)=(!b) := by
      unfold y b
      rw [ih _ _ (by omega)]
      by_cases e : (j+u)%2=1
      · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega)];rfl
    have d : y (j+2)=b := by
      unfold y b
      rw [ih _ _ (by omega),show (j+2+u)%2=(j+u)%2 by omega]
    have e : y (j+3)=(!b) := by
      unfold y
      rw [ih _ _ (by omega),show (j+3+u)%2=(j+1+u)%2 by omega,← ih (t+1) (j+1) (by omega)]
      exact c
    change (ladder t y (i+1)).1=_
    rw [h,ladder,ladder,ladder,ladder,e,d,c,a,four]
    unfold b
    rw [show (j+3+(u+1))%2=(j+u)%2 by omega]

end Rule30.HiddenTile.Difference
