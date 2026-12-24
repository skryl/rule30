import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthRead

/-! If the next doubled return reaches precisely the next
bit, the record alternates between the two payloads.
Otherwise all its odd-epoch readings agree. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
open Carrier (ray)

variable {a b : Bool} {p d e : Nat} (r : Record (program a b) p d)
  (s : Record (program a b) (p+p) e)
include r s

theorem bitStep (n : Nat) :
    field (program a b) p d (n+2)=(field (program a b) p d n ^^ decide (e=d+1)) := by
  have g : Bridge.east (program a b) (p+p) (atDepth d-1)=decide (e=d+1) := by
    have u := deeper r s
    by_cases h : e=d+1
    · rw [decide_eq_true h,show atDepth d-1=atDepth e by unfold atDepth;omega,s.change]
    rw [decide_eq_false h,s.still _ (by unfold atDepth;omega),west a b _ (by unfold atDepth;omega)]
  rw [field,field,epoch,epoch,Nat.mul_add,Nat.mul_two,Nat.add_comm,
    ← Bridge.add,edge (twice r.still) (p*n),g,west a b _ (by unfold atDepth;omega)]
  simp

theorem readStep (n : Nat) :
    answer (program a b) p d (n+2)=(answer (program a b) p d n ^^ decide (e=d+1)) := by
  rw [answer,answer,bitStep r s n]
  unfold flip
  simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem compareStep (n : Nat) :
    let out := fun m => ray (epoch (program a b) p (2*m+1)) (lag d+1) (sensor d+1)
    out (n+1)=(out n ^^ decide (e=d+1)) := by
  dsimp only
  rw [compare r (n+1),compare r n,show 2*(n+1)+1=2*n+1+2 by omega,
    readStep r s (2*n+1)]
  cases value d <;> cases answer (program a b) p d (2*n+1) <;>
    cases decide (e=d+1) <;> decide

omit s in
theorem reads (n : Nat) :
    let y := epoch (program a b) p (2*n+1)
    let t := lag d
    let j := sensor d
    let q := answer (program a b) p d (2*n+1)
    (∀u : Nat,u<t → watch y u=true) ∧ watch y t=false ∧
    ray y t (j-1)=q ∧ ray y t j=false ∧ ray y t (j+1)=(!value d) ∧
    ray y (t+1) (j+1)=(value d == q) :=
  ⟨fun _ l => prior r _ l,alert r n,arrived r n,drop r n,saved r _,compare r n⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
