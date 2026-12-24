import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthSignal

/-! The first new one in the memory is a marker. Its
generated western neighbour becomes a data bit. The marker
opens the gate, allowing a comparison with the previous bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
open Carrier (ray)

def field (x : Row) (p d n : Nat) :=
  epoch x p n (atDepth d-1)

def answer (x : Row) (p d n : Nat) := flip (field x p d n) (lag d)

variable {a b : Bool} {p d t : Nat} (r : Record (program a b) p d)
include r

theorem moveBit (n : Nat) (l : t≤lag d) :
    let y := epoch (program a b) p (2*n+1)
    ray y t (atDepth d+2*↑t-1)=flip (field (program a b) p d (2*n+1)) t := by
  dsimp only
  induction t with
  | zero => simp [ray,Rule30.run,flip,field]
  | succ t ih =>
    have g := leading r n t
    dsimp only at g
    rw [blank a b t _ (earlier (show t<lag d by omega)).1] at g
    rw [Carrier.advance,
      show atDepth d+2*↑(t+1:Nat)-1-2=atDepth d+2*↑t-1 by omega,
      show atDepth d+2*↑(t+1:Nat)-1-1=atDepth d+2*↑t by omega,
      ih (by omega),g,advanceFlip]
    simp [localRule]

theorem arrived (n : Nat) :
    let y := epoch (program a b) p (2*n+1)
    ray y (lag d) (sensor d-1)=answer (program a b) p d (2*n+1) := by
  have g := moveBit r n (Nat.le_refl _)
  dsimp only at g
  rw [aligned] at g
  exact g

theorem saved (n : Nat) :
    ray (epoch (program a b) p n) (lag d) (sensor d+1)=(!value d) := by
  have h := r.pos
  have g : 0<lag d := by unfold lag;omega
  have e := previous r n (t:=lag d-1) (by omega)
  dsimp only at e
  rw [show lag d=lag d-1+1 by omega,Carrier.advance,
    show sensor d+1-2=sensor d-1 by omega,show sensor d+1-1=sensor d by omega,e.1,e.2]
  simp [localRule]

theorem compare (n : Nat) :
    let y := epoch (program a b) p (2*n+1)
    ray y (lag d+1) (sensor d+1)=(value d == answer (program a b) p d (2*n+1)) := by
  dsimp only
  rw [Carrier.advance,show sensor d+1-2=sensor d-1 by omega,
    show sensor d+1-1=sensor d by omega,arrived r n,drop r n,saved r (2*n+1)]
  cases value d <;> cases answer (program a b) p d (2*n+1) <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth
