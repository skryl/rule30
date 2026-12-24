import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDrive

/-! An arbitrary number of western cells can be stored behind
the same live register. Doubling any return time restores
at least one further cell of this moving memory. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth

def Match (x y : Row) (j : Int) := ∀i : Int,j<i → x i=y i

def Fix (x : Row) (p : Nat) (j : Int) := Match (Bridge.east x p) x j

variable {x y : Row} {j : Int} {p : Nat}

theorem carried (h : Match x y j) (t : Nat) :
    Match (Bridge.east x t) (Bridge.east y t) j := by
  intro i l
  rw [Bridge.east,Bridge.east,Order.shift,Order.shift]
  exact Pin.ahead h t _ (by omega)

theorem edge (h : Match x y j) (t : Nat) :
    Bridge.east x t j=(Bridge.east y t j ^^ (x j ^^ y j)) := by
  have e : x j=(y j ^^ (x j ^^ y j)) := by cases x j <;> cases y j <;> decide
  unfold Bridge.east Order.shift
  rw [show 2*↑t+j=j+2*↑t by omega]
  exact Pin.carry h e t

theorem twice (h : Fix x p j) : Fix x (p+p) (j-1) := by
  intro i g
  rw [← Bridge.add]
  by_cases l : j<i
  · exact (carried h p i l).trans (h i l)
  rw [show i=j by omega,edge h p]
  cases Bridge.east x p j <;> cases x j <;> decide

theorem scale (h : Fix x p j) (k : Nat) : Fix x (p*k) j := by
  induction k with
  | zero => rw [Nat.mul_zero,Fix,Bridge.zero];exact fun _ _ => rfl
  | succ k ih =>
    intro i l
    rw [Nat.mul_succ,← Bridge.add]
    exact (carried ih p i l).trans (h i l)

def period (k : Nat) := 8192*2^k

theorem double (k : Nat) : period (k+1)=period k+period k := by
  unfold period
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]

theorem positive (k : Nat) : 0<period k :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem initial {a b c : Bool} (h : Ready x a b c) : Fix x 8192 (-27) := by
  have r := cycles h 2
  have s : state a b c 2=c := by cases a <;> cases b <;> cases c <;> decide
  rw [s] at r
  intro i l
  have g := (r (i+26).toNat).trans (h (i+26).toNat).symm
  rw [show -26+↑(i+26).toNat=i by omega] at g
  exact g

theorem memory {a b c : Bool} (h : Ready x a b c) (k : Nat) :
    Fix x (period k) (-27-↑k) := by
  induction k with
  | zero => exact initial h
  | succ k ih =>
    rw [double,show -27-↑(k+1:Nat)= -27-↑k-1 by omega]
    exact twice ih

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
