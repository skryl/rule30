import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkTape

/-! With one occupied slot to the east the first comparison
already reaches a second site. Any extension used below is
only a proof device. No physical cell is changed during a run. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
open Carrier (ray Agree)

variable {x : Row} {w : Tape} {k d : Nat} {a b c : Bool}

theorem second (p : Pair x d b c)
    (s : ∀i : Int,0≤i → i≤9 → x i=model b a false i) :
    ray x (4*d+5) 10=(b == c) := by
  let y : Row := fun i => if i≤9 then x i else model b a false i
  have e : Agree 9 x y := by intro i l;unfold y;rw [if_pos l]
  have q := p.pos
  have u : Pair y d b c := by
    refine ⟨q,?_,?_,?_,?_,?_⟩
    · rw [← e 0 (by decide),p.here]
    · rw [← e 1 (by decide),p.ready]
    · rw [← e _ (by unfold mark;omega),p.next]
    · rw [← e _ (by unfold mark;omega),p.data]
    intro i l r
    rw [← e _ (by omega),p.clear i l r]
  have r : Installed y b a false := by
    intro i l h
    unfold y
    split
    · exact s i l (by assumption)
    rfl
  have g : Agree (↑(9:Nat)) (ray x 0) (ray y 0) := by
    intro i l;simpa [ray,Rule30.run] using e i l
  have v : ray y 0 (↑(9:Nat))=true := by
    have m := r 9 (by decide) (by decide)
    have f : model b a false 9=true := by cases b <;> cases a <;> decide +kernel
    simpa [ray,Rule30.run] using m.trans f
  exact (Terminal.remain (i:=10) (Terminal.reset g v) (by omega : 0+1≤4*d+5)
    10 (by decide)).trans (outcomes u r).2.1

theorem localRead (h : Next w k d b c) (v : Bool) (y : Row) :
    ray (prepare v w y) (4*d+1) (output k)=(b == c) := by
  have g := equal (pair h v y)
  rwa [move,show upper k-1+2=output k by unfold output;omega] at g

theorem relay (h : Next w (k+1) d b c) (f : w k=some a) (v : Bool) (y : Row) :
    ray (prepare v w y) (4*d+5) (output k)=(b == c) := by
  have m := install (z:=false) (k:=k+1) (m:=9) (by omega) (by decide)
    h.here (by simpa using f : w (k+1-1)=some a) (by omega) v y
  have g := second (pair h v y) m
  rwa [move,show upper (k+1)-1+10=output k by unfold output upper;omega] at g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
