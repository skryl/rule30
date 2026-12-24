import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthRecord

/-! At the chosen depth the marker alternates at every
epoch. The next bit west is also a generated state bit,
with period dividing four epochs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth

def epoch (x : Row) (p n : Nat) := Bridge.east x (p*n)

def lag (d : Nat) := (d+1)/2

def sensor (d : Nat) : Int := -26+↑(d%2)

def value (d : Nat) := decide (d%2=1)

def flip (c : Bool) (t : Nat) := c ^^ decide (t%2=1)

variable {a b : Bool} {x : Row} {p d : Nat}

theorem aligned (d : Nat) : atDepth d+2*↑(lag d)=sensor d := by
  unfold atDepth lag sensor;omega

theorem earlier {t : Nat} (h : t<lag d) :
    atDepth d+2*↑t< -26 ∧ atDepth d+2*↑t<sensor d-1 := by
  unfold atDepth sensor
  unfold lag at h
  omega

theorem near (d : Nat) : sensor d= -26 ∨ sensor d= -25 := by
  unfold sensor;omega

theorem advanceFlip (c : Bool) (t : Nat) : flip c (t+1)=(!flip c t) := by
  unfold flip
  by_cases h : t%2=1
  · rw [decide_eq_true h,decide_eq_false (by omega)];cases c <;> decide
  rw [decide_eq_false h,decide_eq_true (by omega)];cases c <;> decide

theorem matchEpoch (r : Record x p d) (n : Nat) :
    Match (epoch x p n) x (atDepth d) := scale r.still n

theorem even (r : Record x p d) (n : Nat) :
    Match (epoch x p (2*n)) x (atDepth d-1) := by
  rw [epoch,← Nat.mul_assoc,Nat.mul_two]
  exact scale (twice r.still) n

theorem odd (r : Record x p d) (n : Nat) :
    epoch x p (2*n+1) (atDepth d)=true := by
  rw [epoch,Nat.mul_succ,← Bridge.add]
  exact (carried (even r n) p (atDepth d) (by omega)).trans r.change

theorem quadruple (r : Record x p d) (m n : Nat) :
    Match (epoch x p (4*n+m)) (epoch x p m) (atDepth d-2) := by
  have g := scale (twice (twice r.still)) n
  rw [show atDepth d-1-1=atDepth d-2 by omega,
    show p+p+(p+p)=p*4 by omega] at g
  rw [epoch,epoch,Nat.mul_add,← Nat.mul_assoc,← Bridge.add]
  exact carried g (p*m)

theorem payload (r : Record x p d) (m n : Nat) :
    epoch x p (4*n+m) (atDepth d-1)=epoch x p m (atDepth d-1) :=
  quadruple r m n _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
