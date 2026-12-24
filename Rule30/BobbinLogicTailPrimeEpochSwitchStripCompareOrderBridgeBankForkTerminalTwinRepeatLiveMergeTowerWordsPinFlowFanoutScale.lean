import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutBand

/-! At distances comparable to 2^n, each band contributes
at least 2^(m-n) distinct hits in a common interval proportional
to 2^m. Summing 2^n disjoint bands gives 2^m per scale. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout

def size (k r : Nat) := 6*(r+2*k+22)

def window (k r n : Nat) := size k r*2^n

def offset (r b : Nat) := r+8*b

def band (h : Int) (r b : Nat) := h+↑(offset r b)

theorem short (k r : Nat) {n b : Nat} (g : b<2^(n+1)) :
    delay k (offset r b)≤window k r n := by
  have h := Nat.mul_le_mul_left (r+2*k) (show 1≤2^n from Nat.two_pow_pos _)
  rw [Nat.mul_one] at h
  rw [Nat.pow_succ] at g
  rw [delay,length,offset,window,size,Nat.mul_assoc,Nat.add_mul]
  omega

theorem factor (k r : Nat) {n m : Nat} (l : n≤m) :
    window k r m=window k r n*2^(m-n) := by
  rw [window,window,Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le l]

variable {x y : Row} {h : Int} {s k t n m : Nat}

def contribution (x y : Row) (h : Int) (t k r m b : Nat) :=
  hits x y (band h r b) t (window k r m)

theorem scale (p : Source x y h s k) (l : s≤t) (g : n≤m)
    (r b : Nat) (e : b<2^(n+1)) :
    2^(m-n)≤contribution x y h t k r m b := by
  rw [contribution,band,factor k r g]
  exact visits p l _ (short k r e) _

theorem layer (p : Source x y h s k) (l : s≤t) (g : n≤m) (r : Nat) :
    2^m≤total (2^n) (fun i => contribution x y h t k r m (2^n+i)) := by
  have e : 2^n*2^(m-n)=2^m := by rw [←Nat.pow_add,Nat.add_sub_of_le g]
  apply Nat.le_trans (Nat.le_of_eq e.symm)
  apply below
  intro i a
  exact scale p l g r _ (by rw [Nat.pow_succ];omega)

theorem sum (p : Source x y h s k) (l : s≤t) (g : n≤m) (r : Nat) :
    n*2^m≤total (2^n) (contribution x y h t k r m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.pow_succ 2 n,Nat.mul_two,splitAt]
    exact Nat.add_le_add (ih (by omega)) (layer p l (by omega) r)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
