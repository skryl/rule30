import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthOrbit

/-! Compute each depth by a bounded scan of the generated
memory. The initial row is fixed once, independently of the
number of digits or observation times. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace

def scan (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := scan x n
    if 0<i then i else if x (atDepth (n+1)) then n+1 else 0

theorem nothing {x : Row} (n : Nat)
    (g : ∀i : Nat,0<i → i≤n → x (atDepth i)=false) : scan x n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan]
    have h := ih (fun i l u => g i l (by omega))
    simp only [h,g (n+1) (by omega) (by omega)]
    rfl

theorem found {x : Row} {d : Nat}
    (l : 0<d) (g : x (atDepth d)=true)
    (h : ∀i : Nat,0<i → i<d → x (atDepth i)=false)
    (n : Nat) (r : d≤n) : scan x n=d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : d≤n
    · simp only [scan,ih e,if_pos l]
    have u := nothing (x:=x) n (fun i a b => h i a (by omega))
    have v : d=n+1 := by omega
    subst d
    simp [scan,u,g]

def depth (a b : Bool) (k : Nat) :=
  scan (Bridge.east (program a b) (period k)) (2*period k)

def time (a b : Bool) (k : Nat) := lag (depth a b k)
def site (a b : Bool) (k : Nat) := sensor (depth a b k)

theorem rank (a b : Bool) (k : Nat) :
    k<depth a b k ∧ depth a b k≤2*period k ∧ Record (program a b) (period k) (depth a b k) := by
  obtain ⟨d,l,h,r⟩ := existsRecord a b k
  have f : depth a b k=d := by
    refine found r.pos r.change ?_ _ h
    intro i p q
    rw [r.still (atDepth i) (by unfold atDepth;omega),west _ _ _ (by unfold atDepth;omega)]
  rw [f]
  exact ⟨l,h,r⟩

theorem step (a b : Bool) (k : Nat) : depth a b k<depth a b (k+1) := by
  have s := (rank a b (k+1)).2.2
  rw [double] at s
  exact deeper (rank a b k).2.2 s

theorem increase (a b : Bool) {i k : Nat} (l : i<k) :
    depth a b i<depth a b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have g := step a b k
    by_cases h : i=k
    · subst i;exact g
    exact Nat.lt_trans (ih (by omega)) g

theorem positiveTime (a b : Bool) (k : Nat) : 0<time a b k := by
  have h := (rank a b k).1
  unfold time lag;omega

theorem later (a b : Bool) {i k : Nat} (l : i+1<k) :
    time a b i<time a b k := by
  have h := step a b i
  have f := increase a b l
  unfold time lag;omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace
