import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnRead

/-! The incoming target is independently writable at time zero.
Its new value is relayed continuously to its next use. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
open Carrier (ray)

def sample (x : Row) (n t : Nat) (i : Int) :=
  Rule30.run x (4096*n+t) (↑(4096*n:Nat)+i-↑t)

theorem rayAt (x : Row) (n t : Nat) (i : Int) :
    sample x n t i=ray (Bridge.east x (4096*n)) t i := by
  rw [restart,sample,ray,show ↑(4096*n:Nat)+i-↑t=
    2*↑(4096*n:Nat)+i-↑(4096*n+t:Nat) by omega]

variable {x y : Row} {a b c d : Bool}

theorem data (h : Ready x a b c) : x (-26)=c :=
  (here h).trans (layout a b c).1

theorem other (h : Ready x a b c) (g : Ready y a b d) (i : Int) (r : -26<i) :
    x i=y i := by
  have e : code a b c >>> 1=code a b d >>> 1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  have f := congrArg (fun u : Nat => u.testBit (i+25).toNat) e
  dsimp only at f
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,← h,← g,
    show -26+↑(1+(i+25).toNat:Nat)=i by omega] at f
  exact f

theorem transport (h : Ready x a b c) (g : Ready y a b d) (t : Nat) :
    Rule30.run x t (↑t-26)=(Rule30.run y t (↑t-26) ^^ (c ^^ d)) := by
  have a0 : x (-26)=(y (-26) ^^ (c ^^ d)) := by
    rw [data h,data g];cases c <;> cases d <;> decide
  have f := Pin.carry (other h g) a0 t
  rw [ray,ray,show -26+2*↑t-↑t=↑t-26 by omega] at f
  exact f

theorem old (h : Ready x a b c) (n : Nat) :
    sample x n 0 (-26)=state a b c n := by
  rw [rayAt]
  simpa [ray,Rule30.run] using data (cycles h n)

theorem result (h : Ready x a b c) (n : Nat) :
    sample x n 13 0=sample x (n+1) 0 (-26) := by
  rw [rayAt,old h,state]
  exact (inputs (cycles h n)).2.2

theorem reuse (h : Ready x a b c) (n : Nat) :
    let q := sample x n 13 0
    sample x (n+1) 5 (-16)=(b == q) ∧
    sample x (n+1) 9 (-8)=(b == q) ∧
    sample x (n+1) 13 0=next a b q := by
  dsimp only
  rw [result h n,old h,rayAt,rayAt,rayAt]
  exact inputs (cycles h (n+1))

theorem closed (h : Ready x a b c) (n : Nat) :
    let q := sample x n 0 (-26)
    sample x n 1 0=false ∧ sample x n 5 0=a ∧ sample x n 9 0=(a == b) ∧
    sample x n 13 0=next a b q ∧ sample x (n+1) 0 (-26)=next a b q := by
  dsimp only
  rw [old h,old h,state,rayAt,rayAt,rayAt,rayAt]
  obtain ⟨p,r,s,u⟩ := series (cycles h n)
  exact ⟨p,r,s,u,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
