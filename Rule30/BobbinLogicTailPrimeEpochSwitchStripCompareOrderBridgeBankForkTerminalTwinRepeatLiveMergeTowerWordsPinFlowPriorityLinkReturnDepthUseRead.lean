import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUsePins

/-! A generated marker at depth seven is in exactly the
original Priority format. Plug its actual contents into
the single-slot reader without intervening at any tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
open Carrier (ray)

theorem original : Entry (program false false) false false false false := by
  intro i
  rw [program,install,show encode false false false false=base <<< 10 by decide +kernel,
    Nat.testBit_shiftLeft]
  split
  · rw [decide_eq_true (by omega),Bool.true_and,
      show (-36+↑i-(-26):Int).toNat=i-10 by omega];rfl
  rw [decide_eq_false (by omega)];rfl

variable {z : Row} {u x y : Bool}

theorem record (h : Entry z true u x y) : Pair (station z 3) 1 true u := by
  have g := ready h
  have f := (g 1).trans (Return.layout false false true).2.1
  have p := pins h
  refine ⟨by decide,data g,f,p.1,p.2.1,?_⟩
  intro i l r
  unfold mark at l
  have e := (layout true u x y).2.2.2.2.1 ⟨(6+i).toNat,by omega⟩
  dsimp only at e
  rw [← h] at e
  rw [station,Order.shift,show upper 3-1+i= -36+↑((6+i).toNat+4:Nat) by unfold upper;omega]
  exact e

theorem receive (h : Entry z true u x y) :
    (∀t : Nat,t<4 → watch z t=true) ∧
    ray z 4 (-26)=u ∧ ray z 4 (-25)=false ∧ ray z 4 (-24)=false ∧ ray z 5 (-24)=u := by
  have r := record h
  obtain ⟨f,g,k⟩ := Link.arrived r
  have v := Link.equal r
  rw [move] at f g k v
  refine ⟨?_,f,g,k,?_⟩
  · intro t l
    obtain ⟨a,b⟩ := known r l
    rw [move] at a b
    change Carrier.ray z t (-26)=true at a
    change Carrier.ray z t (-25)=true at b
    rw [watch,a,b];rfl
  exact v.trans (by cases u <;> decide)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
