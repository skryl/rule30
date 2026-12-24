import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturn

-- A 39-cell initial word ending at ray 12.
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return

def code (a b c : Bool) :=
  (2+c.toNat) ||| ((2+b.toNat) <<< 8) ||| ((2+a.toNat) <<< 16) |||
  (3 <<< 24) ||| (7988 <<< 26)

def next (a b c : Bool) := (!(a || b) ^^ c)

def Ready (x : Row) (a b c : Bool) := Frame x (-26) (code a b c)

set_option maxHeartbeats 15000000 in
theorem checked : ∀a b c : Bool,travel (code a b c) 4096=code a b (next a b c) := by
  decide +kernel

theorem bounds : ∀a b c : Bool,code a b c<2^39 := by decide +kernel

variable {x : Row} {a b c : Bool}

theorem fixed (h : Ready x a b c) (i : Int) (r : 12<i) : x i=false := by
  have g := h (i+26).toNat
  rw [show -26+↑(i+26).toNat=i by omega] at g
  exact g.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bounds a b c)
    (Nat.pow_le_pow_right (by decide) (by omega))))

theorem step (h : Ready x a b c) : Ready (Bridge.east x 4096) a b (next a b c) := by
  unfold Ready
  rw [← checked]
  exact flow h 4096

def state (a b c : Bool) : Nat → Bool
  | 0 => c
  | n+1 => next a b (state a b c n)

theorem cycles (h : Ready x a b c) (n : Nat) :
    Ready (Bridge.east x (4096*n)) a b (state a b c n) := by
  induction n with
  | zero => rw [Nat.mul_zero,Bridge.zero,state];exact h
  | succ n ih => rw [Nat.mul_succ,← Bridge.add,state];exact step ih

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
