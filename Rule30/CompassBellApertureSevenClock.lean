import Rule30.CompassBellApertureSevenDifference

/-!
Two successive prefix sums of a leading 2 give the alternating
clock word. Its last coordinate recognizes precisely the last
required prefix pass, without comparing the tape length.
-/
namespace Rule30.Watched.Control.Seven.Scan

def period (k : Nat) := 2*2^k

theorem positive (k : Nat) : 2≤period k := by
  have e : 0<2^k := Nat.two_pow_pos _
  unfold period
  omega

theorem twice (k : Nat) : period (k+1)=2*period k := by
  unfold period
  rw [Nat.pow_succ];omega

theorem dual {n : Nat} (x : Line) (k : Nat) (h : n≤period k) (i : Nat) :
    power D x (period k-n) i =
      power P x n i+2*lag (power P x n) (2^k) i+lag (power P x n) (period k) i := by
  have a := square (power P x n) k i
  change power D (power P x n) (period k) i=_ at a
  rw [show period k=n+(period k-n) by omega,power_add,invert] at a
  exact a

theorem focus {n i k : Nat} (x : Line) (h : n≤period k) (l : i<2^k) :
    power P x n i=power D x (period k-n) i := by
  rw [dual x k h,lag,lag,if_neg (by omega),if_neg (by unfold period;omega)]
  exact (show ∀ a : Digit,a=a+2*0+0 by decide) _

theorem decode {i k : Nat} (x : Line) (l : i<2^k) :
    power P x (period k-1) i=D x i ∧ power P x (period k-2) i=D (D x) i := by
  have := positive k
  rw [focus x (by omega : period k-1≤period k) l,
    focus x (by omega : period k-2≤period k) l,
    show period k-(period k-1)=1 by omega,show period k-(period k-2)=2 by omega]
  exact ⟨rfl,rfl⟩

def seed (i : Nat) : Digit := if i=0 then 2 else 0
def clock := power P seed 2
def stage (r : Nat) := power P clock r

theorem flat (i : Nat) : P seed i=2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [P,ih,seed,if_neg (by omega)];rfl

theorem alternates (i : Nat) : clock i=if i%2=0 then 2 else 0 := by
  change P (P seed) i=_
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [P,ih,flat]
    split
    · rw [if_neg (by omega)];rfl
    rw [if_pos (by omega)];rfl

theorem even (r i : Nat) : 2*power P seed r i=0 := by
  induction r generalizing i with
  | zero => rw [power,seed];split <;> decide
  | succ r ih =>
    induction i with
    | zero => exact ih 0
    | succ i hi =>
      rw [power,P]
      exact (show ∀ a b : Digit,2*a=0 → 2*b=0 → 2*(a+b)=0 by decide) _ _ hi (ih _)

theorem zero_after {i r : Nat} (h : r<i) : power D seed r i=0 := by
  induction r generalizing i with
  | zero => rw [power,seed,if_neg (by omega)]
  | succ r ih =>
    rw [power,D,lag,if_pos (by omega),ih (by omega),ih (by omega)];rfl

private theorem on_clock {k n i : Nat} (h : n≤period k) (l : i<period k) :
    power P seed n i=power D seed (period k-n) i := by
  rw [dual seed k h,lag,lag,if_neg (by omega : ¬period k≤i)]
  have b : 2*(if 2^k≤i then power P seed n (i-2^k) else 0)=0 := by
    split
    · exact even _ _
    rfl
  rw [b]
  exact (show ∀ a : Digit,a=a+0+0 by decide) _

theorem last (k r : Nat) (hr : r+1<period k) :
    stage (r+1) (period k-1)=if r+2=period k then 2 else 0 := by
  rw [stage,clock,←power_add]
  split
  · rw [show 2+(r+1)=period k+1 by omega,power]
    have a (i : Nat) (l : i<period k) : power P seed (period k) i=seed i := by
      rw [on_clock (Nat.le_refl (period k)) l,Nat.sub_self,power]
    have b (i : Nat) (l : i<period k) : P (power P seed (period k)) i=2 := by
      induction i with
      | zero => rw [P,a _ l];rfl
      | succ i ih => rw [P,ih (by omega),a _ l,seed,if_neg (by omega)];rfl
    exact b _ (by omega)
  · rw [on_clock (k:=k) (by omega) (by omega),zero_after (by omega)]

end Rule30.Watched.Control.Seven.Scan
