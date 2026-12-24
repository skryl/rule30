import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendBoard

/-! All operands are supplied on common physical sites.
Changing the single control switches the remote operation
without changing the initial word or the schedule. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
open Use (cell)

structure Program (i s p n : Nat) (v : Bool) (w : Nat → Bool) : Prop where
  sent : Delivered (board i p v w) i s p n
  compare : choice (board i p v w) i s=v
  output : result (board i p v w) i s p=(w 0 ^^ v)
  suffix : ∀j : Nat,0<j → j≤n →
    cell (state (board i p v w) i s) p (target i p+j)=w j
  next : 2≤n → cell (state (board i p v w) i s) (p+1) (target i p+2)=
    (w 2 ^^ (w 1 || (w 0 ^^ v)))
  further : 4≤n → Steps (state (board i p v w) i s) p (target i p)
    (w 0 ^^ v) (w 1) (w 2) (w 3) (w 4)

variable {i s p n : Nat} {v : Bool} {w : Nat → Bool}

theorem run (l : 0<p) (a : Delivered (board i p v w) i s p n) :
    Program i s p n v w := by
  have b := a.raw.symm.trans (control _ _ _ _)
  have c : result (board i p v w) i s p=(w 0 ^^ v) := by
    rw [result,targetBit l,b]
  refine ⟨a,b,c,fun j t u => (a.kept j t u).trans (literal l i v w j),?_,?_⟩
  · intro g
    rw [firstWrite a g,literal l,literal l,c]
  intro g
  have q := steps a g
  simp only [literal l,c] at q
  exact q

theorem exact (l : 0<p) (g : Room p n)
    (r : ResumeAt (board i p v w) i (target i p+n) s) :
    Program i s p n v w :=
  run l (deliver (loaded _ _ _ _) (gap _ _ _ _) l g r)

theorem always (l : 0<p) (g : Room p n) (i j : Nat) (v : Bool) (w : Nat → Bool) :
    Program i (start i (target i p+n) j) p n v w :=
  run l (repeatAt (loaded _ _ _ _) (prefixClear _ _ _ _) (gap _ _ _ _) l g j)

theorem common (i n distance limit : Nat) :
    ∃s p : Nat,limit<s ∧ distance<p ∧
      ∀v : Bool,∀w : Nat → Bool,Program i s p n v w := by
  let p := 2^n*(distance+1)
  have b := Orbit.bound (distance+1) n
  have a : distance<p := by unfold p;omega
  exact ⟨_,p,late i (target i p+n) limit,a,
    always (by omega) (ordinary ⟨_,rfl⟩) i limit⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
