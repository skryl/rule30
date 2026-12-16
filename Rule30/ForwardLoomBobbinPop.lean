import Rule30.ForwardLoomBobbinFifo

/-! One FIFO step consumes exactly the zeros before a high, then
that high, and appends its appendant's high positions at the rear. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)

def pop (s : State) : State := match s.ones with
  | [] => s
  | r::xs => ⟨next s.write r,xs++put s.write r⟩

theorem skip (m t : Nat) (v : Word) :
    scan (phase t) (zeros m++v)=scan (phase (t+m)) v := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    change scan (phase t+1) (zeros m++v)=_
    rw [←phase.add,ih,show t+1+m=t+(m+1) by omega]

theorem advance {w v : Word} {t m : Nat}
    (h : line source w t=zeros m++true::v) :
    let r := phase (t+m)
    let tail := scan (phase (t+m+1)) v
    (read w t).ones=r::tail.ones ∧
    line source w (t+m+1)=v++birth r ∧
    read w (t+m+1)=pop (read w t) := by
  dsimp only
  have a : read w t=pre [phase (t+m)] (scan (phase (t+m+1)) v) := by
    rw [read,h,skip,scan,←phase.add]
    rfl
  have b : line source w (t+m+1)=v++birth (phase (t+m)) := by
    have e := sweep (x:=zeros m++[true]) (y:=v)
      (w:=w) (t:=t) (by rw [List.append_assoc];exact h)
    rw [skip,scan,List.length_append,zeros,copies.length] at e
    change line source w (t+(1*m+1))=v++(birth (phase (t+m))++[]) at e
    rwa [Nat.one_mul,List.append_nil,←Nat.add_assoc] at e
  rw [a]
  refine ⟨rfl,b,?_⟩
  rw [read,b,scan.append,one]
  rfl

theorem finish {w : Word} {t : Nat} (h : (read w t).ones=[]) (k : Nat) :
    line source w (t+k)=[] ↔ (line source w t).length≤k := by
  have e := produced w t
  rw [h] at e
  constructor
  · intro a
    by_cases l : (line source w t).length≤k
    · exact l
    exact False.elim ((offset _ _ [] t k (List.append_nil _).symm (by omega)).1 a)
  intro l
  have a := blank w _ (k-(line source w t).length) e
  rwa [Nat.add_assoc,Nat.add_sub_of_le l] at a

end Rule30.ForwardLoom.Bobbin.Fifo
