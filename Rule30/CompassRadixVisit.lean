import Rule30.CompassRadixBranch

/-!
The final visit may follow arbitrarily many promotions. Its output
is the actual literal value of the retained Gray record. The peer
reading at that stage is the adjacent input record.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix.Panel
open Gray (gray index)
open HeadContact (Stops)
open Ruler (frame)
variable (q : Panel)

theorem terminalVisit {w n k : Nat} (h : terminal w n k) :
    ∃ m, k=index m ∧ q.atStage n k=q.row m ∧ terminal w m k ∧
      q.span n (write n k)=q.offset n k+q.last k+q.offset n k ∧
      ∀ i≥k, (gray m).testBit i=(gray n).testBit i := by
  refine command (w:=w) (k:=k) (motive:=fun b =>
    ∃ m, k=index m ∧ q.atStage b k=q.row m ∧ terminal w m k ∧
      q.span b (write b k)=q.offset b k+q.last k+q.offset b k ∧
      ∀ i≥k, (gray m).testBit i=(gray b).testBit i) ?_ ?_ n h
  · intro b u g
    exact ⟨b,u,by rw [Sweep.Panel.atStage,q.first u,Ruler.origin],g,
      by simp [q.first u,q.outside u],fun _ _ => rfl⟩
  intro b j u p g ih
  obtain ⟨m,a,e,t,r,f⟩ := ih
  refine ⟨m,a,?_,t,?_,?_⟩
  · rw [Sweep.Panel.atStage,q.push u p,Ruler.add,q.enter u];exact e
  · rw [q.push u p,q.inside u g p];omega
  intro i hi
  have x := (q.feeds u).2.2 i (by omega)
  rw [Gray.state,Gray.state,Gray.separated,Gray.separated] at x
  exact (f i hi).trans x

def markAt (n k : Nat) := q.offset n k+29*q.pulse k
def display (n k : Nat) := frame (q.row n) (q.markAt n k) (q.tap (k+1))

theorem physical {w n k : Nat} (h : terminal w n k) :
    let y := q.atStage n k
    Stops y q.source (q.distance k) ∧ q.peer y k=false ∧
      q.offset n k+q.sample k 1<q.markAt n k ∧ q.markAt n k<q.span n (write n k) ∧
      q.display n k=(q.result y k ^^ q.bias k) ∧
      q.display n k=(gray (write n k)).testBit k := by
  obtain ⟨m,a,e,_,r,f⟩ := q.terminalVisit h
  have g := q.atEnd k
  dsimp only
  rw [e]
  have b : q.display n k=q.latch (q.row m) k := by
    rw [display,markAt,Ruler.add]
    change frame (q.atStage n k) _ _=_
    rw [e,q.late]
  refine ⟨q.stop a,?_,?_,?_,b.trans (Chime.Panel.physical q a).2.2.2.symm,?_⟩
  · rw [q.operand a,Gray.state,Gray.separated,f _ (by omega),h.1.2.2]
  · rw [markAt];omega
  · rw [markAt];omega
  rw [b,q.tentative a,Gray.state,Gray.separated,f _ (by omega),change];simp

end Rule30.Rotor.Front.Pair.Compass.Radix.Panel
