import Rule30.RingReleaseSweepTransfer

/-! Install the records in reverse chronological order. The depth
for a new operand is chosen to give every already-used operand a
complete return, independently of its value. -/
namespace Rule30.RingRelease.Sweep
open RingScan
set_option Elab.async false
set_option maxHeartbeats 900000

abbrev Program := Nat → Op

def plan : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 =>
    let (l,d) := plan j
    let h := width d+l
    (h,d+2^h)
def size (n : Nat) := (plan n).1
def delay (n : Nat) := (plan n).2
def depth (n : Nat) := delay n+1
def record (f : Program) (e : Tape) (n : Nat) := cell (delay n) (f n) (e n)
def board (f : Program) (e : Tape) : Nat → Tape
  | 0 => dark
  | j+1 => add (depth j) (record f e j) (board f e j)
def memory (f : Program) (e : Tape) : Nat → Tape
  | 0 => dark
  | j+1 => put (width (delay j)) (tape (record f e j)) (memory f e j)

theorem extent (n : Nat) : size (n+1)=width (delay n)+size n := rfl
theorem distance (n : Nat) : depth (n+1)=depth n+2^size (n+1) := by
  rw [depth,depth,show delay (n+1)=delay n+2^size (n+1) by rfl];omega

theorem fits (n : Nat) : depth n+1<size (n+1) := by rw [extent,width,depth];omega

theorem later {i j : Nat} (l : i<j) : depth i+1<depth j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [distance]
    have : size (j+1)<2^size (j+1) := Nat.lt_two_pow_self
    have := fits j
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|h
    · omega
    have := ih h;omega

theorem longer {i j : Nat} (l : i≤j) : size i≤size j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];omega
    have := ih (by omega)
    rw [extent];omega

theorem earlier {i j : Nat} (l : i<j) : size i<size j := by
  have h := longer (show i+1≤j from l)
  rw [extent,width] at h;omega

variable (f : Program) (e : Tape)

theorem room (n : Nat) : span (depth n) (record f e n)=width (delay n) := measure _ _ _

theorem build (n : Nat) :
    board f dark (n+1)=put (width (delay n)) (steps (tape (raw (delay n) (f n))) (delay n))
      (board f dark n) := by
  rw [board,add,room,record,depth,show dark n=false by rfl,physical]

theorem finite (n i : Nat) (l : size n≤i) : board f e n i=false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [extent] at l
    rw [board,add,room,put,if_neg (by omega),ih _ (by omega)]

theorem ready (n i : Nat) (l : i<size n) :
    passes (board f e n) (depth n) i=memory f e n i := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    rw [distance,repeats _ _ _ _ l,board,openWord,room,memory]
    rw [extent] at l
    by_cases p : i<width (delay n)
    · rw [left _ _ p,left _ _ p]
    rw [put,put,if_neg p,if_neg p,ih _ (by omega)]

theorem exposed (n i : Nat) (l : i<size (n+1)) :
    passes (board f e (n+1)) (depth n) i=memory f e (n+1) i := by
  rw [←ready _ _ _ _ l,distance,repeats _ _ _ _ l]

theorem intact {s n t : Nat} (h : s≤n) (u : t≤depth s) (i : Nat) :
    passes (board f e n) t (size n-size s+i)=passes (board f e s) t i := by
  induction n with
  | zero => rw [show s=0 by omega,Nat.sub_self,Nat.zero_add]
  | succ n ih =>
    by_cases d : s=n+1
    · rw [d,Nat.sub_self,Nat.zero_add]
    have l : s≤n := by omega
    have r : t≤depth n := by
      rcases Nat.eq_or_lt_of_le l with rfl|m
      · exact u
      have := later m;omega
    have b := longer l
    rw [board,show size (n+1)-size s+i=span (depth n) (record f e n)+
      (size n-size s+i) by rw [room,extent];omega,untouched _ _ _ _ _ r,ih l]

end Rule30.RingRelease.Sweep
