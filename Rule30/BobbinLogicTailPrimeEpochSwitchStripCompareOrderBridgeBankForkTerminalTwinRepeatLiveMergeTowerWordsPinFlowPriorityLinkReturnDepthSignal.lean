import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthEpoch

/-! Every epoch begins with both watched cells high.
At the predicted time both remain high at epochs 4n,
but at least one falls at epochs 2n+1. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
open Carrier (ray)

def watch (y : Row) (t : Nat) := ray y t (-26) && ray y t (-25)

variable {a b : Bool} {p d t : Nat}

theorem reference (a b : Bool) (d t : Nat) :
    ray (program a b) t (sensor d)=true ∧
    ray (program a b) t (sensor d-1)=value d := by
  have f := trace a b t
  rcases near d with h|h
  · have g : value d=false := by
      unfold value;unfold sensor at h;exact decide_eq_false (by omega)
    rw [h,g]
    exact ⟨f.1,blank a b _ _ (by decide)⟩
  have g : value d=true := by
    unfold value;unfold sensor at h;exact decide_eq_true (by omega)
  rw [h,g]
  exact ⟨f.2,f.1⟩

variable (r : Record (program a b) p d)
include r

theorem prior (n : Nat) (l : t<lag d) :
    watch (epoch (program a b) p n) t=true := by
  have g := matchEpoch r n
  have f := (earlier l).1
  rw [watch,Pin.ahead g t _ f,Pin.ahead g t (-25) (by omega),
    (trace a b t).1,(trace a b t).2]
  rfl

theorem previous (n : Nat) (l : t<lag d) :
    let y := epoch (program a b) p n
    ray y t (sensor d)=true ∧ ray y t (sensor d-1)=value d := by
  have g := matchEpoch r n
  have f := (earlier l).2
  dsimp only
  rw [Pin.ahead g t _ (by omega),Pin.ahead g t _ f]
  exact reference a b d t

theorem idle (n : Nat) : watch (epoch (program a b) p (4*n)) (lag d)=true := by
  have f := quadruple r 0 n
  rw [Nat.add_zero,show epoch (program a b) p 0=program a b by
    rw [epoch,Nat.mul_zero,Bridge.zero]] at f
  have h := aligned d
  have l := near d
  rw [watch,Pin.ahead f _ _ (by omega),Pin.ahead f _ _ (by omega),
    (trace a b _).1,(trace a b _).2]
  rfl

theorem hold (n : Nat) :
    ray (epoch (program a b) p (2*n)) (lag d) (sensor d)=true := by
  have h := aligned d
  rw [Pin.ahead (even r n) _ _ (by omega)]
  exact (reference a b d _).1

theorem leading (n t : Nat) :
    let i := atDepth d+2*↑t
    ray (epoch (program a b) p (2*n+1)) t i=(!ray (program a b) t i) := by
  have f : epoch (program a b) p (2*n+1) (atDepth d)=
      (program a b (atDepth d) ^^ true) := by
    have l := r.pos
    rw [odd r,west a b _ (by unfold atDepth;omega)];rfl
  have g := Pin.carry (matchEpoch r (2*n+1)) f t
  simpa using g

theorem drop (n : Nat) :
    ray (epoch (program a b) p (2*n+1)) (lag d) (sensor d)=false := by
  have h := leading r n (lag d)
  dsimp only at h
  rw [aligned,(reference a b d _).1] at h
  exact h

theorem alert (n : Nat) : watch (epoch (program a b) p (2*n+1)) (lag d)=false := by
  have h := drop r n
  rcases near d with g|g <;> rw [g] at h <;> simp [watch,h]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
