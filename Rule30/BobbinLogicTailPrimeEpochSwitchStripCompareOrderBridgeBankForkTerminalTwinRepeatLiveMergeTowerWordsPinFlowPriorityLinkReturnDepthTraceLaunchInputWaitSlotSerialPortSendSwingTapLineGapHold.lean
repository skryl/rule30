import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapTable

/-! At adjacent levels a fixed input cannot alternate W
while taking the same command path. At larger gaps both
outputs are fixed unless the spacing is exactly two. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
open Use (cell)

variable {z a : Row} {i : Nat} (h : Seed z) (f : Free z i a)
include h f

theorem states (n : Nat) :
    pair z a i n=(test z i ^^ payload a (depth z i),answer z i ^^ bias z a i) ∨
    pair z a i n=(firstMask z i ^^ payload a (depth z i),low z i ^^ bias z a i) := by
  have q : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases q with q|q
  · exact Or.inl ((congrArg (pair z a i) q).trans (even h f _))
  exact Or.inr ((congrArg (pair z a i) q).trans (odd h f _))

theorem sameChoice (e : depth z (i+1)≠depth z i+2) (m n : Nat)
    (l : command (sample a i m) (depth z i)=command (sample a i n) (depth z i)) :
    written (sample a i m) (depth z i)=written (sample a i n) (depth z i) := by
  change (pair z a i m).1=(pair z a i n).1 at l
  change (pair z a i m).2=(pair z a i n).2
  by_cases p : depth z (i+1)=depth z i+1
  · have q : (test z i ^^ payload a (depth z i))≠(firstMask z i ^^ payload a (depth z i)) := by
      rw [test,if_pos p,code]
      exact (show ∀x y : Bool,(!x ^^ y)≠(x ^^ y) by decide) _ _
    rcases states h f m with g|g <;> rcases states h f n with r|r <;> rw [g,r] at l ⊢
    · exact False.elim (q l)
    · exact False.elim (q l.symm)
  have q : answer z i=low z i := by rw [answer,if_neg p,if_neg e]
  rcases states h f m with g|g <;> rcases states h f n with r|r <;>
    simp only [g,r,q]

theorem far (l : depth z i+2<depth z (i+1)) (n : Nat) :
    pair z a i n=(firstMask z i ^^ payload a (depth z i),low z i ^^ bias z a i) := by
  rcases states h f n with g|g
  · rw [g,test,answer,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact g

theorem direct (l : payload a (depth z i)=false) : bias z a i=target a (depth z i) := by
  have w : Match a z (atDepth (22+depth z i+2)) := by
    intro j u
    by_cases q : j=atDepth (22+depth z i+1)
    · subst j;rw [h.blank _ (by unfold atDepth;omega)];exact l
    exact f _ (by unfold atDepth at *;omega)
  rw [bias,written,written,advanceAt,advanceAt,cell,cell,edge w,
    h.blank _ (by unfold atDepth;omega),Bool.xor_false]
  exact (show ∀x y : Bool,((x ^^ y) ^^ x)=y by decide) _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
