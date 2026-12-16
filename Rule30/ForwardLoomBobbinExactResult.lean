import Rule30.ForwardLoomBobbinExactInput

/-! Each input and gate output is exercised by an ordinary high
command. The final Boolean controls exhaustion, with no readout
schedule needed for that predicate. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Exact
open HiddenTile.Ivy.Fifo (Word line table tick)
open Action (Gate answers result nand)

def verdict := Ends.mk ⟨4,[0]⟩ ⟨0,[]⟩

theorem decision (u : Word) (gs : List Gate) :
    (∃t,line source (install verdict u gs) t=[]) ↔ outcome u gs=true := by
  rw [equivalent]
  cases outcome u gs with
  | false =>
    refine iff_of_false ?_ Bool.false_ne_true
    rintro ⟨n,h⟩
    exact Depth.survives [0] ⟨by decide,by simp⟩ n h
  | true => exact iff_of_true ⟨0,rfl⟩ rfl

theorem lastGate (u : Word) (gs : List Gate) (g : Gate) :
    outcome u (gs++[g])=g (result u gs) := by
  have e (v : Word) :
      answers v (gs++[g])=answers v gs++[g (v++answers v gs)] := by
    induction gs generalizing v with
    | nil => simp [answers]
    | cons h gs ih =>
      rw [List.cons_append,answers,answers,ih,List.cons_append,List.append_assoc]
      rfl
  simp only [outcome,result,e,←List.append_assoc,←List.cons_append,
    List.getLast?_concat,Option.getD_some]

theorem recognize (n : Nat) (g : Gate) :
    ∃z : Word → Word,(∀u,u.length=n → ((∃t,line source (z u) t=[]) ↔ g u=true)) ∧
      ∀u v,u.length=n → v.length=n → (z u).length=(z v).length := by
  refine ⟨fun u=>install verdict u [g],?_,?_⟩
  · intro u _
    rw [decision,show [g]=[]++[g] from rfl,lastGate,result,answers,List.append_nil]
  exact fun u v l r=>sameWidth _ _ _ _ _ (l.trans r.symm) rfl

def slot (i : Nat) := 2+5*(i+1)
def date (z : Ends) (u : Word) (gs : List Gate) (i : Nat) :=
  stamp (install z u gs) (slot i+1)
def mark (x : Bool) := if x then [false] else Y

theorem ready (z : Ends) (u : Word) (gs : List Gate) (i : Nat)
    (l : i<(result u gs).length) :
    let s := read (install z u gs) (stamp (install z u gs) (slot i))
    (∃ys,s.ones=0::ys) ∧ s.write=phaseOf (result u gs)[i] := by
  have h := positions z [] (stages u gs) false (i+1)
    (by rw [List.nil_append,stages.eval,List.length_cons];omega)
  simp only [List.nil_append,stages.eval,List.getElem_cons_succ] at h
  dsimp only
  rw [exact,slot,turns.add,loaded]
  exact h

theorem generated (z : Ends) (u : Word) (gs : List Gate) (i : Nat)
    (l : i<(result u gs).length) :
    let t := date z u gs i
    let w := install z u gs
    let b := (result u gs)[i]
    phase t=phaseOf b ∧ ∃ys,line source w t=true::ys ∧
      line source w (t+1)=ys++mark b := by
  obtain ⟨⟨xs,g⟩,e⟩ := ready z u gs i l
  have a : phase (date z u gs i)=phaseOf (result u gs)[i] := by
    rw [date,stamp,←scan.write,←read]
    exact e
  have b : ∃ys,line source (install z u gs) (date z u gs i)=P++ys := by
    rw [date,stamp,produced,g,children,List.flatMap_cons]
    exact ⟨_,rfl⟩
  obtain ⟨ys,h⟩ := b
  refine ⟨a,_,h,?_⟩
  dsimp only
  have r : table source (date z u gs i)=mark (result u gs)[i] := by
    change birth (phase _)=_
    rw [a]
    cases (result u gs)[i] <;> rfl
  rw [tick,h,r]
  rfl

theorem increasing (z : Ends) (u : Word) (gs : List Gate) (i j : Nat)
    (a : i<j) (l : j<(result u gs).length) : date z u gs i<date z u gs j := by
  let w := install z u gs
  have m (t n : Nat) : stamp w t≤stamp w (t+n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [Nat.add_succ,stamp];omega
  have b : stamp w (slot i+1+1)≤date z u gs j := by
    have f := m (slot i+1+1) (slot j+1-(slot i+1+1))
    rw [Nat.add_sub_of_le (by unfold slot;omega)] at f
    exact f
  obtain ⟨ys,h,_⟩ := (generated z u gs i (by omega)).2
  rw [stamp] at b
  change date z u gs i+(line source (install z u gs) (date z u gs i)).length≤_ at b
  rw [h,List.length_cons] at b
  omega

theorem xor (x y : Bool) :
    (∃t,line source (install verdict [x,y] Action.xorGates) t=[]) ↔ x≠y := by
  rw [decision]
  cases x <;> cases y <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Exact
