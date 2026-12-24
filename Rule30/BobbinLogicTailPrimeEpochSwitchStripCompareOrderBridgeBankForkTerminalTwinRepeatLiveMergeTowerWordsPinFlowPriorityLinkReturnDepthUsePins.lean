import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUse

/-! Distinguish the original controller, the generated record
at depths 7 and 8 and two independently loaded targets at
depths 9 and 10. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use

def view (z : Row) (n d : Nat) := epoch z 8192 n (atDepth d)

theorem layout : ∀m u x y : Bool,
    let a := encode m u x y
    a.testBit 0=y ∧ a.testBit 1=x ∧ a.testBit 2=u ∧ a.testBit 3=m ∧
    (∀j : Fin 6,a.testBit (j.val+4)=false) ∧ a >>> 10=base := by decide +kernel

variable {z : Row} {m u x y : Bool}

theorem ready (h : Entry z m u x y) : Ready z false false true := by
  intro i
  change z (-26+↑i)=base.testBit i
  rw [← (layout m u x y).2.2.2.2.2,Nat.testBit_shiftRight,
    show -26+↑i= -36+↑(10+i:Nat) by omega,h]

theorem pins (h : Entry z m u x y) :
    z (atDepth 7)=m ∧ z (atDepth 8)=u ∧ z (atDepth 9)=x ∧ z (atDepth 10)=y := by
  obtain ⟨a,b,c,d,_⟩ := layout m u x y
  exact ⟨(h 3).trans d,(h 2).trans c,(h 1).trans b,(h 0).trans a⟩

theorem advance (h : Entry z m u x y) :
    Entry (Bridge.east z 8192) (!m) (u ^^ (!m)) (x ^^ u) (y ^^ m ^^ x) := by
  change Frame _ _ (step m u x y)
  rw [← checked];exact flow h 8192

theorem installed (h : Entry z m u x y) (n : Nat) :
    Entry (epoch z 8192 n) (view z n 7) (view z n 8) (view z n 9) (view z n 10) := by
  have e : ∃a b c d,Entry (epoch z 8192 n) a b c d := by
    induction n with
    | zero => rw [epoch,Nat.mul_zero,Bridge.zero];exact ⟨m,u,x,y,h⟩
    | succ n ih =>
      obtain ⟨a,b,c,d,r⟩ := ih
      rw [epoch,Nat.mul_succ,← Bridge.add]
      exact ⟨_,_,_,_,advance r⟩
  obtain ⟨a,b,c,d,r⟩ := e
  obtain ⟨p,q,v,w⟩ := pins r
  rw [← p,← q,← v,← w] at r
  exact r

theorem stepAt (h : Entry z m u x y) (n : Nat) :
    view z (n+1) 7=(!view z n 7) ∧
    view z (n+1) 8=(view z n 8 ^^ (!view z n 7)) ∧
    view z (n+1) 9=(view z n 9 ^^ view z n 8) ∧
    view z (n+1) 10=(view z n 10 ^^ view z n 7 ^^ view z n 9) := by
  have r := advance (installed h n)
  rw [epoch,Bridge.add,← Nat.mul_succ] at r
  exact pins r

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
