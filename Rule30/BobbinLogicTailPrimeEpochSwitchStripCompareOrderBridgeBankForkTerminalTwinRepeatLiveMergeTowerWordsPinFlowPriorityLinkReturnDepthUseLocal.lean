import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseTarget

/-! Identify the individual Rule 30 gates making the writes.
For the second gate the first low guard occurs at tick zero
or four according to the generated payload. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use

def cell (z : Row) (t d : Nat) := Bridge.east z t (atDepth d)

def delay (u : Bool) := if u then 4 else 0

theorem physical (z : Row) (p t d : Nat) :
    cell (epoch z 8192 p) t d=Rule30.run z (8192*p+t) (↑(8192*p+t:Nat)+atDepth d) := by
  rw [cell,epoch,Bridge.add,Bridge.site]

theorem localStep (z : Row) (t d : Nat) :
    cell z (t+1) (d+2)=(cell z t (d+2) ^^ (cell z t (d+1) || cell z t d)) := by
  unfold cell
  rw [Bridge.stepEast,
    show atDepth (d+2)+1=atDepth (d+1) by unfold atDepth;omega,
    show atDepth (d+2)+2=atDepth d by unfold atDepth;omega]
  rfl

theorem snapshot : ∀m u x y : Bool,
    let a := travel (encode m u x y) 4
    a.testBit 0=y ∧ a.testBit 1=x ∧ a.testBit 2=(u ^^ (!m)) ∧
    a.testBit 3=(!m) := by decide +kernel

theorem early : ∀u x y : Bool,∀j : Fin 4,
    (travel (encode true u x y) j.val).testBit 3=true ∧
    (travel (encode false true x y) j.val).testBit 2=true := by decide +kernel

variable {z : Row} {m u x y : Bool}

theorem fourth (h : Entry z m u x y) :
    cell z 4 10=y ∧ cell z 4 9=x ∧ cell z 4 8=(u ^^ (!m)) ∧ cell z 4 7=(!m) := by
  obtain ⟨a,b,c,d⟩ := snapshot m u x y
  have r := flow h 4
  exact ⟨(r 0).trans a,(r 1).trans b,(r 2).trans c,(r 3).trans d⟩

theorem firstGate (h : Entry z true u x y) :
    (∀t : Nat,t<4 → cell z t 7=true) ∧
    cell z 4 7=false ∧ cell z 4 8=u ∧ cell z 4 9=x ∧ cell z 5 9=(x ^^ u) := by
  obtain ⟨_,b,c,d⟩ := fourth h
  have f : cell z 4 8=u := by simpa using c
  refine ⟨fun t l => (flow h t 3).trans (early u x y ⟨t,l⟩).1,d,f,b,?_⟩
  rw [localStep z 4 7,b,f,d]
  simp

theorem secondGate (h : Entry z false u x y) :
    let t := delay u
    (∀s : Nat,s<t → cell z s 8=true) ∧
    cell z t 8=false ∧ cell z t 9=x ∧ cell z t 10=y ∧
    cell z (t+1) 10=(y ^^ x) := by
  cases u with
  | false =>
    obtain ⟨_,a,b,c⟩ := pins h
    dsimp only [delay]
    simp only [Bool.false_eq_true,↓reduceIte]
    have v : cell z 0 8=false := by rw [cell,Bridge.zero,a]
    have w : cell z 0 9=x := by rw [cell,Bridge.zero,b]
    have q : cell z 0 10=y := by rw [cell,Bridge.zero,c]
    refine ⟨by omega,v,w,q,?_⟩
    rw [localStep z 0 8,v,w,q];simp
  | true =>
    obtain ⟨a,b,c,_⟩ := fourth h
    have r : cell z 4 8=false := by simpa using c
    refine ⟨fun s l => (flow h s 2).trans (early true x y ⟨s,l⟩).2,r,b,a,?_⟩
    change cell z (4+1) (8+2)=(y ^^ x)
    rw [localStep z 4 8,a,b,r];simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
