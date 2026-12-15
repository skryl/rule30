import Rule30.ForwardLoomDialList

/-! Four quarter-period shifts at one dyadic tap realize
all four pairs of singleton outputs. This uses the unmodified
Queue clock and a single common shift of the time origin. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch formula)

abbrev Rule := Nat → Bool → Bool

def rank (i : Nat) := 3*i+2
def tap (c : Clock) (i : Nat) := c.tap (rank i)
def unit (i : Nat) := 2^(3*i+1)
def bit (c : Clock) (i t : Nat) := c.row t (tap c i)

def turn (a b x y : Bool) :=
  if a=x ∧ b=y then 0 else
  if b=x ∧ (!a)=y then 1 else
  if (!a)=x ∧ (!b)=y then 2 else 3

private theorem fits : ∀ a b x y : Bool,
    let n := turn a b x y
    n<4 ∧
      (if n=0 then a else if n=1 then b else if n=2 then !a else !b)=x ∧
      (if n=0 then b else if n=1 then !a else if n=2 then !b else a)=y := by
  decide

theorem quarter (c : Clock) (i t : Nat) :
    bit c i (t+unit i*2)=(!bit c i t) := by
  rw [bit,bit,tap,unit,←Nat.pow_succ]
  exact Bool.eq_not_of_ne (c.front t (rank i)).1

theorem advance (c : Clock) (i t : Nat) (x y : Bool) :
    let n := turn (bit c i t) (bit c i (t+unit i)) x y
    n<4 ∧ bit c i (t+unit i*n)=x ∧ bit c i (t+unit i*n+unit i)=y := by
  let n := turn (bit c i t) (bit c i (t+unit i)) x y
  have g := fits (bit c i t) (bit c i (t+unit i)) x y
  change n<4 ∧ _ at g ⊢
  have p : n<4 := g.1
  have f : bit c i (t+unit i*n)=
      (if n=0 then bit c i t else if n=1 then bit c i (t+unit i)
       else if n=2 then !bit c i t else !bit c i (t+unit i)) := by
    obtain h|h|h|h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    · simp [h]
    · simp [h]
    · simp [h,quarter]
    simp [h,show t+unit i*3=t+unit i+unit i*2 by omega,quarter]
  have u : bit c i (t+unit i*n+unit i)=
      (if n=0 then bit c i (t+unit i) else if n=1 then !bit c i t
       else if n=2 then !bit c i (t+unit i) else bit c i t) := by
    obtain h|h|h|h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    · simp [h]
    · simp [h,show t+unit i+unit i=t+unit i*2 by omega,quarter]
    · simp [h,show t+unit i*2+unit i=t+unit i+unit i*2 by omega,quarter]
    simp [h,show t+unit i*3+unit i=t+unit i*2+unit i*2 by omega,quarter]
  exact ⟨p,f.trans g.2.1,u.trans g.2.2⟩

theorem dates (i : Nat) :
    launch (3*i) [true]=launch (3*i) [false]+unit i ∧
    launch (3*i) [false]=launch (3*i) []+unit i*2 := by
  simp only [formula,unit,Nat.pow_succ]
  change 2^(3*i)*7=2^(3*i)*5+2^(3*i)*2 ∧ 2^(3*i)*5=2^(3*i)*1+2^(3*i)*2*2
  omega

end Rule30.ForwardLoom.Spark
