import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerSeek

/-! One clock convention includes the original gate at rank
zero and every new position strictly above it. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
open Carrier (ray Agree)
open Clock (Returns)

def width (p n : Nat) := p*2^n

def age (x : Row) (p n : Nat) := (rank x p n-1)*width p n

def get (x : Row) (p t n : Nat) := ray x t (rank x p n)

theorem double (p n : Nat) : width p (n+1)=width p n+width p n := by
  rw [width,width,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem divides (p : Nat) {i j : Nat} (h : i≤j) : width p i ∣ width p j :=
  Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 h)

variable {x : Row} {p i j t : Nat}

theorem mature (h : Base x p) (l : i≤j) : age x p i≤age x p j := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_refl _
  exact Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.le_of_lt (higher h l)) 1)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l)))

theorem still (h : Base x p) (n : Nat) (g : age x p n≤t) :
    Returns x (↑(rank x p n)-1) t (width p n) := by
  cases n with
  | zero =>
    simpa [rank,width] using h.west.later (Nat.zero_le t)
  | succ n => exact (tap h n).prior.later g

theorem cycle (h : Base x p) (n : Nat) (g : age x p n≤t) :
    Returns x (rank x p n) t (width p (n+1)) := by
  cases n with
  | zero =>
    rw [double]
    simpa [rank,width] using h.full.later (Nat.zero_le t)
  | succ n =>
    rw [double]
    exact (tap h n).cycle.later g

theorem doubled (h : Base x p) (n : Nat) (g : age x p n≤t) :
    get x p (t+width p n) n=(!get x p t n) := by
  cases n with
  | zero => simpa [get,rank,width] using h.flip t
  | succ n => exact (tap h n).flip t g

theorem silent (h : Base x p) (n : Nat) (g : age x p n≤t) :
    ray x t (↑(rank x p n)-1)=false := by
  by_cases b : ray x t (↑(rank x p n)-1)=false
  · exact b
  have f : ray x t (↑(rank x p n)-1)=true := by simpa using b
  have z := doubled h n (t:=t+1) (by omega)
  rw [get,get,show t+1+width p n=t+width p n+1 by omega,
    Carrier.advance,Carrier.advance,still h n g _ (by omega),
    still h n g _ (Int.le_refl _),f] at z
  simp [localRule] at z

theorem physical (h : Base x p) (n : Nat) (g : age x p n≤t) :
    get x p (t+1) n=(ray x t (↑(rank x p n)-2) ^^ get x p t n) := by
  rw [get,get,Carrier.advance,silent h n g,localRule,Bool.false_or]

theorem earlier (h : Base x p) (l : i<j) (g : age x p j≤t) :
    get x p (t+width p j) i=get x p t i :=
  still h j g _ (by have := higher h l; omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower
