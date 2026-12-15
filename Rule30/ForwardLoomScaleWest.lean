import Rule30.ForwardLoomScaleApproach
import Rule30.HiddenTileInstall

/-! Install only the western inverse. It sees the idle period-34 pair
and the cutoff length. Neither the pin nor the score is an argument. -/
namespace Rule30.ForwardLoom.Scale
open HiddenTile Weave
open HiddenTile.Station (prepend four)
open Ruler (frame)

def ramp (p : Nat) (y : Nat → Bool) : Nat → Bool × Bool
  | 0 => ((pair p).testBit 0,(pair p).testBit 1)
  | i+1 => prepend (ramp p y i) (y i)

def rewind (p : Nat) : Nat → Nat → Bool
  | 0 => fun i => decide (i%2=1)
  | u+1 => fun i => (ramp p (rewind (p+1) u) (i+1)).1

def Lower (x : Row) (p T : Nat) := ∀ i : Nat, x (-↑T-↑i-1)=rewind p T i
def Stripe (x : Row) (t : Nat) := ∀ i : Int, i≤ -2 → run x t i=decide (i%2=0)

theorem recover {x : Row} {j : Int} {t p : Nat} {y : Nat → Bool}
    (c : Strip (frame x t) j 2 (pair p))
    (h : ∀ i : Nat, frame x t (j-↑i-1)=(ramp p y (i+1)).1) (i : Nat) :
    frame x (t+1) (j-↑i-1)=y i := by
  have a := c 0 (by decide)
  have b := c 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at a b
  have g : (frame x t (j-↑i) || frame x t (j-↑i+1))=
      ((ramp p y i).1 || (ramp p y i).2) := by
    cases i with
    | zero => rw [Int.natCast_zero,Int.sub_zero,a,b];rfl
    | succ i =>
      rw [show j-↑(i+1)+1=j-↑i by omega,show j-↑(i+1)=j-↑i-1 by omega,h]
      have z : frame x t (j-↑i)=(ramp p y i).1 := by
        cases i with
        | zero => simpa only [Int.natCast_zero,Int.sub_zero] using a
        | succ i => rw [show j-↑(i+1)=j-↑i-1 by omega,h]
      rw [z]
      rfl
  rw [advance,show j-↑i-1+1=j-↑i by omega,show j-↑i-1+2=j-↑i+1 by omega,h,localRule,g]
  simp [ramp,prepend]

variable {x : Row} {p T : Nat}

theorem Lower.trace (h : Lower x p T)
    (a : ∀ t, t<T → Strip (frame x t) (-↑T) 2 (pair (p+t)))
    (t u : Nat) (eq : t+u=T) :
    ∀ i : Nat, frame x t (-↑T-↑i-1)=rewind (p+t) u i := by
  induction t generalizing u with
  | zero => rw [Ruler.origin,Nat.add_zero,show u=T by omega];exact h
  | succ t ih =>
    have z := ih (u+1) (by omega)
    rw [←Nat.add_assoc]
    exact recover (a t (by omega)) (y:=rewind (p+t+1) u) z

theorem Lower.stripe (h : Lower x p T)
    (a : ∀ t, t<T → Strip (frame x t) (-↑T) 2 (pair (p+t))) :
    Stripe x T := by
  intro i hi
  have z := h.trace a T 0 rfl (-i-1).toNat
  rw [frame,show -↑T-↑(-i-1).toNat-1+↑T=i by omega,rewind] at z
  rw [z,decide_eq_decide]
  omega

theorem Stripe.later (h : Stripe x T) (u : Nat) : Stripe x (T+u) := by
  induction u with
  | zero => exact h
  | succ u ih =>
    intro i hi
    rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i hi]
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠0 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false g,decide_eq_true (show (i-1)%2=0 by omega),
      decide_eq_true (show (i+1)%2=0 by omega)]
    rfl

theorem tail (p t i : Nat) (hi : 3*t≤i) :
    rewind p t i=decide ((i+t)%2=1) := by
  induction t generalizing i p with
  | zero => rfl
  | succ t ih =>
    let j := i-3
    have l : 3*t≤j := by unfold j;omega
    have h : i=j+3 := by unfold j;omega
    let y := rewind (p+1) t
    let b := decide ((j+t)%2=1)
    have a : y j=b := ih _ _ l
    have c : y (j+1)=(!b) := by
      unfold y b
      rw [ih _ _ (by omega)]
      by_cases e : (j+t)%2=1
      · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega)];rfl
    have d : y (j+2)=b := by
      unfold y b
      rw [ih _ _ (by omega),show (j+2+t)%2=(j+t)%2 by omega]
    have e : y (j+3)=(!b) := by
      unfold y
      rw [ih _ _ (by omega),show (j+3+t)%2=(j+1+t)%2 by omega,← ih (p+1) (j+1) (by omega)]
      exact c
    change (ramp p y (i+1)).1=_
    rw [h,ramp,ramp,ramp,ramp,e,d,c,a,four]
    unfold b
    rw [show (j+3+(t+1))%2=(j+t)%2 by omega]

end Rule30.ForwardLoom.Scale
