import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRange

/-! While the generated marker is high, the payload U and
first target X both invert on every tick. At its first low
they are combined. Equal transport phases cancel exactly. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range

def read (d : Nat) (u : Bool) := value d == flip u (lag d)

def operation (d : Nat) (u x y : Bool) := y ^^ ((x ^^ u) || read d u)

structure Inputs (z : Row) (d : Nat) (u x y : Bool) : Prop where
  payload : z (atDepth (d+1))=u
  first : z (atDepth (d+2))=x
  second : cell z (lag d+1) (d+3)=y

variable {z : Row} {d t : Nat} {u x y : Bool}

theorem left (z : Row) (t d : Nat) (l : 0<d) :
    cell z (t+1) (d+1)=(cell z t (d+1) ^^ (cell z t d || cell z t (d-1))) := by
  have r := localStep z t (d-1)
  rwa [show d-1+2=d+1 by omega,show d-1+1=d by omega] at r

theorem phase (p : Pulse z d) (g : Inputs z d u x y) (l : t≤lag d) :
    cell z t (d+1)=flip u t ∧ cell z t (d+2)=flip x t := by
  induction t with
  | zero => simp [cell,Bridge.zero,g.payload,g.first,flip]
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [left _ _ _ p.pos,localStep z t d,p.high t (by omega),a,b,
      advanceFlip u t,advanceFlip x t]
    simp

theorem parity (u x : Bool) (t : Nat) :
    (flip x t ^^ flip u t)=(x ^^ u) := by
  unfold flip
  cases x <;> cases u <;> cases decide (t%2=1) <;> decide

theorem simultaneous (p : Pulse z d) (g : Inputs z d u x y) :
    cell z (lag d+1) (d+1)=read d u ∧ cell z (lag d+1) (d+2)=(x ^^ u) := by
  obtain ⟨a,b⟩ := phase p g (Nat.le_refl _)
  rw [left _ _ _ p.pos,localStep z (lag d) d,p.low,p.saved,a,b]
  refine ⟨?_,?_⟩
  · unfold read
    cases value d <;> cases flip u (lag d) <;> decide
  simpa using parity u x (lag d)

theorem nextWrite (p : Pulse z d) (g : Inputs z d u x y) :
    cell z (lag d+2) (d+3)=operation d u x y := by
  obtain ⟨a,b⟩ := simultaneous p g
  rw [localStep z (lag d+1) (d+1),g.second,a,b]
  rfl

theorem choices (p : Pulse z d) (g : Inputs z d u x y) :
    cell z (lag d+2) (d+3)=
      (if read d u then !y else y ^^ cell z (lag d+1) (d+2)) := by
  rw [nextWrite p g,(simultaneous p g).2,operation]
  cases read d u <;> cases x <;> cases y <;> cases u <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range
