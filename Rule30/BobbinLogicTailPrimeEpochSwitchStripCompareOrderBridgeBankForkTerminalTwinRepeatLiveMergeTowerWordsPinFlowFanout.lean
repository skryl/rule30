import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowRoute

/-! Finite sums for counting recurring writes in rectangular
windows of space and time. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

variable {n m : Nat} {f g : Nat → Nat}

theorem empty (n : Nat) : total n (fun _ => 0)=0 := by
  induction n <;> simp [total, *]

theorem add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i+g i)=total n f+total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih];omega

theorem exchange (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i))=total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total,empty]
  | succ n ih =>
    simp only [total,ih,←add]

theorem splitAt (n m : Nat) (f : Nat → Nat) :
    total (n+m) f=total n f + total m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    change total (n+m) f+f (n+m)=total n f+(total m (fun i => f (n+i))+f (n+m))
    rw [ih]
    omega

theorem mono (h : ∀i : Nat,i<n → f i≤g i) : total n f≤total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih fun i e => h i (by omega)) (h n (by omega))

theorem constant (n a : Nat) : total n (fun _ => a)=n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem below {a : Nat} (h : ∀i : Nat,i<n → a≤f i) : n*a≤total n f := by
  rw [←constant]
  exact mono h

theorem included {i : Nat} (f : Nat → Nat) (h : i<n) : f i≤total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · omega
    exact Nat.le_trans (ih l) (Nat.le_add_right _ _)

theorem pick (h : 0<n) (a : Nat) (l : n*a≤total n f) : ∃i : Nat,i<n ∧ a≤f i := by
  apply Classical.byContradiction
  intro q
  have z : ∀i : Nat,i<n → f i+1≤a := by
    intro i p
    have e : ¬a≤f i := fun k => q ⟨i,p,k⟩
    omega
  have u := mono (n:=n) (f:=fun i => f i+1) (g:=fun _ => a) z
  rw [add,constant,constant,Nat.mul_one] at u
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
