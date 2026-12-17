import Rule30.GridFeedbackIndependent

/-!
The first two turns can be affected by the program and its
data. From turn 2 onward, successive, disjoint pairs of fresh
digits give three possible settings that enable each link and one
that disables it. The exact count holds for every earlier prefix.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input)
open Wire (Digits)
open Wire.Head (flip)
open Product (Same)

def flag (k : Key) (s : Input) (w : Digits) (j : Nat) :=
  reuse (turn k s w (j+2))

theorem stable (k : Key) (s : Input) (j : Nat) {w v : Digits}
    (p : Same v w (2*j+3)) : flag k s v j=flag k s w j := by
  rw [flag,flag,reuse_test,reuse_test,Logic.awake,Logic.awake,
    east k s (j+2) p 2 (by omega),east k s (j+2) p 3 (by omega)]

def sumFour (w : Digits) (i : Nat) (f : Digits → Nat) :=
  f w + f (flip w i) + f (flip w (i+1)) + f (flip (flip w i) (i+1))

theorem exactly (k : Key) (s : Input) (w : Digits) (j : Nat) :
    sumFour w (2*j+1) (fun v => (flag k s v j).toNat)=3 := by
  have a : Rightmost (turn k s w j) (turn k s (flip w (2*j+1)) j) (-1) :=
    enters k s w j 1
  have b (v : Digits) : Rightmost (turn k s v j) (turn k s (flip v (2*j+2)) j) (-2) :=
    enters k s v j 2
  have f (v : Digits) : turn k s v (j+2)=run (turn k s v j) 4 := by
    rw [turn,turn,show tick (j+2)=tick j+4 by unfold tick;omega,run_add]
  simp only [sumFour,flag,reuse_test,f]
  exact Logic.exact_count a (b _) (b _)

theorem branch (k : Key) (s : Input) (w : Digits) (j : Nat) (b : Bool) :
    sumFour w (2*j+1) (fun v => (flag k s v j == b).toNat)=3^b.toNat := by
  have e := exactly k s w j
  unfold sumFour at *
  exact (show ∀ x y z t a : Bool,x.toNat+y.toNat+z.toNat+t.toNat=3 →
    (x==a).toNat+(y==a).toNat+(z==a).toNat+(t==a).toNat=3^a.toNat by decide)
    _ _ _ _ _ e

/-- Enumerate both settings at each of n disjoint pairs starting
at i. Each leaf is one ordinary tape, equal to w everywhere else. -/
def count (f : Digits → Bool) (i : Nat) (w : Digits) : Nat → Nat
  | 0 => (f w).toNat
  | n+1 => sumFour w i (fun v => count f (i+2) v n)

theorem factor (p q : Digits → Bool) (i : Nat)
    (fixed : ∀ w v,Same v w i → p v=p w) (w : Digits) (n : Nat) :
    count (fun u => p u && q u) i w n=(p w).toNat * count q i w n := by
  induction n generalizing i w with
  | zero =>
    rw [count,count]
    exact (show ∀ x y : Bool,(x && y).toNat=x.toNat*y.toNat by decide) _ _
  | succ n ih =>
    have d (u v) (h : Same v u (i+2)) := fixed u v (fun j l => h _ (by omega))
    have change (v : Digits) (j : Nat) (h : i≤j) : p (flip v j)=p v := by
      apply fixed
      intro k l
      rw [Wire.Head.flip,if_neg (by omega)]
    rw [count,count,sumFour,sumFour]
    simp only [ih _ d,change _ _ (Nat.le_refl i),change _ _ (Nat.le_succ i),Nat.mul_add]

def accepts (k : Key) (s : Input) (w : Digits) (p : Nat → Bool) (j : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (flag k s w j == p j) && accepts k s w p (j+1) n

def highs (p : Nat → Bool) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (p j).toNat + highs p (j+1) n

theorem patterns (k : Key) (s : Input) (w : Digits) (p : Nat → Bool) (j n : Nat) :
    count (fun v => accepts k s v p j n) (2*j+1) w n=3^(highs p j n) := by
  induction n generalizing j w with
  | zero => rfl
  | succ n ih =>
    let a := fun u => flag k s u j == p j
    let b := fun u => accepts k s u p (j+1) n
    have e (u v) (g : Same v u (2*j+1+2)) : a v=a u := by
      unfold a
      rw [stable k s j g]
    have f (v : Digits) : count b (2*j+1+2) v n=3^(highs p (j+1) n) := by
      rw [show 2*j+1+2=2*(j+1)+1 by omega]
      exact ih _ _
    change sumFour w (2*j+1) (fun v => count (fun u => a u && b u) (2*j+1+2) v n)=_
    rw [highs,Nat.pow_add,←branch k s w j (p j)]
    simp only [sumFour,factor a b _ e,f,Nat.add_mul]
    rfl

theorem uninterrupted (k : Key) (s : Input) (w : Digits) (j n : Nat) :
    count (fun v => accepts k s v (fun _ => true) j n) (2*j+1) w n=3^n := by
  have g : highs (fun _ => true) j n=n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [highs,ih];simp [Nat.add_comm]
  rw [patterns,g]

end Rule30.Grid.Feedback
