import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutClock

/-! Once the common finite prefix of each orbit has
entered its period, the same simultaneous receivers and
their exact neighbourhoods recur on a fixed schedule. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
open Carrier (ray Agree)
open Clock (Returns)

def blocks (r m : Nat) := (extent r m+4)/5

def stride (k r m : Nat) := 4*k*2^blocks r m

def settle (s k r m : Nat) := s+5*(stride k r m-4*k)+2*blocks r m

variable {x y : Row} {h pin : Int} {s k t r m a : Nat}

theorem pos (p : Coupled x y h s k) (r m : Nat) : 0<stride k r m :=
  Nat.mul_pos (Nat.mul_pos (by decide) (positive p)) (Nat.two_pow_pos _)

theorem settled (p : Coupled x y h s k) (r m : Nat) :
    Returns x (h+↑(extent r m)) (settle s k r m) (stride k r m) := by
  have e := Scan.West.blocks (period p) (Nat.mul_pos (by decide) (positive p)) (blocks r m)
  exact e.narrow (by unfold blocks;omega)

structure Run (x y : Row) (h pin : Int) (k r m a t : Nat) (f : Nat → Int) : Prop where
  gap : 0<stride k r m
  loop : ∀n : Nat,
    let u := t+stride k r m*n
    Batch x y h pin r m a u f ∧
    Agree (h+↑(extent r m)) (ray x u) (ray x t) ∧
    Agree (h+↑(extent r m)) (ray y u) (ray y t)

theorem repeatable (p : Coupled x y h s k) (q : ∀i : Int,i≠pin → x i=y i)
    (r a : Nat) :
    let m := scales k r a
    ∃t : Nat,settle s k r m≤t ∧ t<settle s k r m+window k r m ∧
      ∃f : Nat → Int,Run x y h pin k r m a t f := by
  intro m
  have l : s≤settle s k r m := by unfold settle;omega
  obtain ⟨u,b,c,f,z⟩ := simultaneous p.toSource q l r a
  refine ⟨u,b,c,f,pos p r m,?_⟩
  intro n v
  have w := ((settled p r m).later b).times n
  have g := ((settled (swap p) r m).later b).times n
  refine ⟨⟨z.limits,z.disjoint,?_⟩,w,g⟩
  intro i e
  apply decision q
  obtain ⟨a,d⟩ := (z.writes i e).current
  have r : f i≤h+↑(extent r m) := Int.le_of_lt (z.limits i e).2
  change ray x v (f i)=ray y v (f i) ∧ ray x (v+1) (f i)≠ray y (v+1) (f i)
  have x1 := Agree.after w 1 (f i) r
  have y1 := Agree.after g 1 (f i) r
  rw [←Carrier.add,←Carrier.add] at x1 y1
  dsimp only [v]
  rw [w _ r,g _ r,x1,y1]
  exact ⟨a,d⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
