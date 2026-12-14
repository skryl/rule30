import Rule30.WatchHeadAlarm

/-!
An arbitrarily wide countdown and a second, growing count. A launch
subtracts one modulo 2^k. Zero before that subtraction adds one to
the second count. The entire updated row supplies the next launch.
The arithmetic here uses two parts of the same odometer.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)

def size (k : Nat) : Nat := 2^k
def low (k n : Nat) := size k - 1 - n % size k
def high (k n : Nat) := n / size k
def rank (k a b : Nat) := size k - 1 - a + size k * b
def odd (b : Nat) := decide (b % 2 = 1)
def direction (k n : Nat) := odd (high k n)
def laps (k n : Nat) := high k n / 2

theorem positive (k : Nat) : 0 < size k := Nat.two_pow_pos _

theorem bound (k n : Nat) : low k n < size k := by
  have := positive k
  unfold low
  omega

theorem coordinates (k a b : Nat) (h : a < size k) :
    low k (rank k a b) = a ∧ high k (rank k a b) = b := by
  have p := positive k
  have q : size k-1-a < size k := by omega
  rw [low,high,rank,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ p,
    Nat.mod_eq_of_lt q,Nat.div_eq_of_lt q]
  omega

theorem identify (k n : Nat) : rank k (low k n) (high k n) = n := by
  have t := Nat.mod_lt n (positive k)
  rw [rank,low,high,show size k-1-(size k-1-n%size k) = n%size k by omega,
    Nat.mod_add_div]

theorem at_zero (k n : Nat) (z : low k n = 0) :
    n+1 = size k * (high k n+1) := by
  have h := identify k n
  have p := positive k
  rw [rank,z] at h
  rw [Nat.mul_succ]
  omega

theorem zero_iff (k n : Nat) : low k n = 0 ↔ size k ∣ n+1 := by
  refine ⟨fun h => ⟨_,at_zero k n h⟩,?_⟩
  rintro ⟨m,hm⟩
  have e : 0 < m := by
    by_cases q : m=0
    · simp [q] at hm
    omega
  have u : n=rank k 0 (m-1) := by
    have r := Nat.mul_succ (size k) (m-1)
    rw [Nat.succ_eq_add_one,show m-1+1=m by omega,←hm] at r
    have := positive k
    unfold rank
    omega
  rw [u]
  exact (coordinates _ _ _ (positive k)).1

theorem move (k n : Nat) :
    low k (n+1) = (if low k n = 0 then size k-1 else low k n-1) ∧
    high k (n+1) = (if low k n = 0 then high k n+1 else high k n) := by
  have h := identify k n
  have b := bound k n
  have p := positive k
  unfold rank at h
  by_cases z : low k n = 0
  · have a : n+1 = rank k (size k-1) (high k n+1) := by
      rw [at_zero k n z,rank,Nat.sub_self,Nat.zero_add]
    rw [if_pos z,if_pos z,a]
    exact coordinates _ _ _ (by omega)
  have a : n+1 = rank k (low k n-1) (high k n) := by
    unfold rank
    omega
  rw [if_neg z,if_neg z,a]
  exact coordinates _ _ _ (by omega)

theorem parity (b : Nat) : odd (b+1) = !odd b := by
  by_cases a : b%2=0
  · simp [odd,a,show (b+1)%2=1 by omega]
  simp [odd,show b%2=1 by omega,show (b+1)%2=0 by omega]

theorem command (k n : Nat) :
    direction k (n+1) = (if low k n=0 then !direction k n else direction k n) ∧
    laps k (n+1) = (if low k n=0 ∧ direction k n then laps k n+1 else laps k n) := by
  simp only [direction,laps,(move k n).2]
  by_cases z : low k n = 0
  · simp only [z,if_true,parity,true_and]
    by_cases h : high k n%2=1
    · rw [if_pos (show odd (high k n) = true by simp [odd,h])]
      omega
    rw [if_neg (show odd (high k n) ≠ true by simp [odd,h])]
    omega
  simp [z]

theorem later (k n : Nat) :
    low k (n+size k) = low k n ∧ high k (n+size k) = high k n+1 := by
  have h : n+size k = rank k (low k n) (high k n+1) := by
    have v := identify k n
    rw [rank] at v
    rw [rank,Nat.mul_succ,←Nat.add_assoc,v]
  rw [h]
  exact coordinates _ _ _ (bound k n)

theorem reverse (k n : Nat) :
    low k (n+size k) = low k n ∧ direction k (n+size k) = !direction k n := by
  exact ⟨(later k n).1,by rw [direction,direction,(later k n).2,parity]⟩

variable (e : Train)

def load (k a b : Nat) := e.install (rank k a b)
def readLow (k : Nat) (x : Row) := size k-1-e.valueAt x k
def readHigh (k w : Nat) (x : Row) := e.valueAt x (k+w) / size k

theorem decoded (k n w : Nat) :
    readLow e k (e.install n) = low k n ∧
    readHigh e k w (e.install n) = high k n % 2^w := by
  rw [readLow,readHigh,e.installed,e.installed,Nat.pow_add]
  exact ⟨rfl,Nat.mod_mul_right_div_self ..⟩

theorem loaded (k a b w : Nat) (h : a < size k) :
    readLow e k (load e k a b) = a ∧
    readHigh e k w (load e k a b) = b % 2^w := by
  have u := decoded e k (rank k a b) w
  rw [(coordinates k a b h).1,(coordinates k a b h).2] at u
  exact u

/-- The newly loaded words give exactly the whole row for the next
step in ray coordinates. There are no extra cells to repair. -/
theorem step (k a b : Nat) (h : a < size k) :
    frame (load e k a b) e.period =
      load e k (if a=0 then size k-1 else a-1) (if a=0 then b+1 else b) := by
  let n := rank k a b
  have t := move k n
  rw [(coordinates _ a b h).1,(coordinates _ a b h).2] at t
  rw [load,e.increment,load,←t.1,←t.2,identify]

theorem serial (k n m w : Nat) :
    let x := frame (e.install n) (e.period*m)
    readLow e k x = low k (n+m) ∧ readHigh e k w x = high k (n+m) % 2^w ∧
    frame x e.period = load e k (low k (n+m+1)) (high k (n+m+1)) := by
  dsimp only
  rw [e.forever,e.increment,load,identify]
  exact ⟨(decoded e k _ w).1,(decoded e k _ w).2,rfl⟩

end Rule30.HeadSplit
