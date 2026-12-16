import Rule30.ForwardLoomBobbinWiring

/-! Every input and generated gate value determines the appendant
of a fresh high command on the same ordinary Bobbin source run.
A data reversal exchanges two X/Y records, with a fixed program. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)

def reportTime (u : Word) (gs : List Gate) (i : Nat) := stamp (board u gs) (slot i+1)

theorem receive (z : State) (y : Word) (i : Nat) (l : i<y.length)
    (a : z.write=0) (b : front z 0)
    (h : ∃p,act z.ones (0::signals y)=signals y++[p]) :
    front (turns z (1+3*i)) 0 ∧ (turns z (1+3*i)).write=value y[i] := by
  obtain ⟨p,e⟩ := h
  have f : front (turn z) 0 := front.move b (by rw [a];rfl)
  have g := path z (signals y) p (by rw [a];exact e)
  rw [history,List.cons.injEq] at g
  rw [turns.add]
  exact repeated _ _ f g.2 i l

theorem receiver (u : Word) (gs : List Gate) (i : Nat) (l : i<(result u gs).length) :
    let s := read (board u gs) (stamp (board u gs) (slot i))
    front s 0 ∧ s.write=value (result u gs)[i] := by
  dsimp only
  rw [exact,slot,turns.add]
  have r := compiled u gs
  apply receive _ _ _ l r.1 r.2.1
  obtain ⟨p,h⟩ := signalTrace u gs
  refine ⟨p,?_⟩
  rw [r.2.2 _ (by rw [List.length_cons,signals.length,result,List.length_append,answers.length])]
  exact h

theorem sourceCommand (u : Word) (gs : List Gate) (i : Nat) (l : i<(result u gs).length) :
    let t := reportTime u gs i
    let w := board u gs
    let x := (result u gs)[i]
    phase t=value x ∧
      ∃ys,line source w t=true::ys ∧ line source w (t+1)=ys++write x := by
  obtain ⟨⟨xs,g⟩,e⟩ := receiver u gs i l
  have a : phase (reportTime u gs i)=value (result u gs)[i] := by
    rw [reportTime,stamp,←scan.write,←read]
    exact e
  have b : ∃ys,line source (board u gs) (reportTime u gs i)=P++ys := by
    rw [reportTime,stamp,produced,g,children,List.flatMap_cons]
    exact ⟨_,rfl⟩
  obtain ⟨ys,h⟩ := b
  refine ⟨a,_,h,?_⟩
  dsimp only
  have r : table source (reportTime u gs i)=write (result u gs)[i] := by
    change birth (phase _)=_
    rw [a]
    cases (result u gs)[i] <;> rfl
  rw [tick,h,r]
  rfl

theorem increasing (u : Word) (gs : List Gate) (i j : Nat)
    (a : i<j) (l : j<(result u gs).length) : reportTime u gs i<reportTime u gs j := by
  let w := board u gs
  have m (t n : Nat) : stamp w t≤stamp w (t+n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [Nat.add_succ,stamp];omega
  have b : stamp w (slot i+1+1)≤reportTime u gs j := by
    have f := m (slot i+1+1) (slot j+1-(slot i+1+1))
    rw [Nat.add_sub_of_le (by unfold slot;omega)] at f
    exact f
  obtain ⟨ys,h,_⟩ := (sourceCommand u gs i (by omega)).2
  rw [stamp] at b
  change reportTime u gs i+(line source (board u gs) (reportTime u gs i)).length≤_ at b
  rw [h,List.length_cons] at b
  omega

def xorGates := [nand 0 1,nand 0 2,nand 1 2,nand 3 4]

theorem xorOutput (x y : Bool) :
    ∃ys,let w := board [x,y] xorGates
        let t := reportTime [x,y] xorGates 5
        line source w t=true::ys ∧ line source w (t+1)=ys++write (x ^^ y) := by
  have l : 5<(result [x,y] xorGates).length := by
    rw [result,List.length_append,answers.length];decide +revert
  have h := (sourceCommand [x,y] xorGates 5 l).2
  have e : (result [x,y] xorGates)[5]=(x ^^ y) := by cases x <;> cases y <;> rfl
  rw [e] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Action
