import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSend

/-! Compare to a trajectory with no incoming control.
The remote target keeps its value until the collision,
then receives its old value XOR the control. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
open Use (cell)

variable {x : Row} {m h p : Nat}

theorem clear (x : Row) (h : Nat) : Fix (base x h) 1 (atDepth h-1) := by
  intro j l
  rw [Bridge.stepEast,Bridge.zero]
  have a : base x h (j+1)=false := if_neg (by omega)
  have b : base x h (j+2)=false := if_neg (by omega)
  rw [a,b];simp [localRule]

theorem stable (x : Row) (h n : Nat) :
    Fix (base x h) (2^n) (atDepth (h+n)-1) := by
  induction n with
  | zero => exact clear x h
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,show atDepth (h+(n+1))-1=atDepth (h+n)-1-1 by
      unfold atDepth;omega]
    exact twice ih

theorem high (x : Row) (h t : Nat) : cell (base x h) t h=x (atDepth h) := by
  have g := scale (clear x h) t (atDepth h) (by omega)
  rw [Nat.one_mul] at g
  exact g.trans (if_pos (Int.le_refl _))

theorem reference (a : Empty x m h) : Agree x (base x h) m := by
  intro i l
  by_cases g : i<h
  · rw [a i l g,base,if_neg (by unfold atDepth;omega)]
  exact (if_pos (by unfold atDepth;omega)).symm

theorem before (a : Empty x m (m+2*p)) (t : Nat) (l : t<p) :
    cell x t (m+2*p)=x (atDepth (m+2*p)) :=
  (behind (reference a) t _ (by omega)).trans (high _ _ _)

theorem arrives (l : 0<p) (a : Empty x m (m+2*p)) :
    cell x p (m+2*p)=(x (atDepth (m+2*p)) ^^ x (atDepth m)) := by
  rw [front (reference a) a _ (Nat.le_refl _),high,
    show base x (m+2*p) (atDepth m)=false by
      rw [base,if_neg (by unfold atDepth;omega)],Bool.xor_false]

def Room (p n : Nat) := ∀x : Row,∀h : Nat,Fix (base x h) p (atDepth (h+n)-1)

theorem ordinary {n : Nat} (q : 2^n ∣ p) : Room p n := by
  obtain ⟨t,rfl⟩ := q
  exact fun x h => scale (stable x h n) t

theorem retained (a : Empty x m (m+2*p)) {n : Nat} (q : Room p n)
    (j : Nat) (l : 0<j) (u : j≤n) :
    cell x p (m+2*p+j)=x (atDepth (m+2*p+j)) := by
  have g := q x (m+2*p)
  rw [behind (reference a) p _ (by omega),cell,g _ (by unfold atDepth;omega),base,
    if_pos (by unfold atDepth;omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
