import Rule30.MovingReelBeadRoute

/-!
Find a selected high, in order, in an ordinary source sweep.
Prove its precise command phase, queue at the pop, binary appendant
and resulting FIFO. This records a real cyclic tag command even
when the binary tape has arbitrarily many intervening zeros.
-/
namespace Rule30.MovingReel.Bead
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)

theorem locate {t : Nat} {v : Word} {x z : Tape} {r : Digit}
    (e : (scan (phase t) v).ones=x++r::z) :
    ∃ l w, v=l++true::w ∧ (scan (phase t) l).ones=x ∧ phase (t+l.length)=r := by
  induction v generalizing t x with
  | nil => simp [scan] at e
  | cons b v ih =>
    rw [scan,←phase.add] at e
    cases b with
    | false =>
      change (scan (phase (t+1)) v).ones=x++r::z at e
      obtain ⟨l,w,eq,a,c⟩ := ih e
      refine ⟨false::l,w,by rw [eq,List.cons_append],?_,?_⟩
      · rw [scan,←phase.add];exact a
      rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega];exact c
    | true =>
      change phase t::(scan (phase (t+1)) v).ones=x++r::z at e
      cases x with
      | nil => exact ⟨[],v,rfl,rfl,(List.cons.inj e).1⟩
      | cons d x =>
        obtain ⟨f,g⟩ := List.cons.inj e
        obtain ⟨l,w,eq,a,c⟩ := ih g
        refine ⟨true::l,w,by rw [eq,List.cons_append],?_,?_⟩
        · rw [scan,←phase.add]
          change phase t::(scan (phase (t+1)) l).ones=d::x
          rw [f,a]
        rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega];exact c

def At (u : Word) (t : Nat) (r : Digit) (q : Digit) (v : Tape) :=
  ∃ k w,t≤k ∧ k<t+(line source u t).length ∧ phase k=r ∧
    line source u k=true::w ∧ line source u (k+1)=w++birth r ∧
    read u k=⟨q,r::v⟩ ∧
    read u (k+1)=⟨next q r,v++put q r⟩

theorem command {t : Nat} {u : Word} {x z : Tape} {q r : Digit}
    (e : read u t=⟨q,x++r::z⟩) :
    At u t r (send q x).write (z++(send q x).ones) := by
  have a := congrArg State.ones e
  obtain ⟨l,w,h,n,p⟩ := locate (t:=t) (v:=line source u t) (x:=x) (z:=z) (r:=r) a
  have f : scan (phase (t+l.length)) (true::w)=⟨q,r::z⟩ := by
    rw [ForwardLoom.Bobbin.Fifo.read,h,scan.append,n,scan.write,pre,State.mk.injEq] at e
    exact congr (congrArg State.mk e.1) (List.append_cancel_left e.2)
  have y : line source u (t+l.length)=true::(w++children x) := by
    have b := sweep h
    rw [n] at b
    exact b
  have m : read u (t+l.length)=⟨(send q x).write,r::(z++(send q x).ones)⟩ := by
    rw [ForwardLoom.Bobbin.Fifo.read,y,←List.cons_append,scan.append,f]
    rfl
  have b := ForwardLoom.Bobbin.Fifo.advance (m:=0) (t:=t+l.length)
    (w:=u) (v:=w++children x) y
  refine ⟨t+l.length,w++children x,by omega,?_,p,y,?_,m,?_⟩
  · rw [h,List.length_append,List.length_cons];omega
  · rw [←p];exact b.2.1
  rw [b.2.2,m];rfl

end Rule30.MovingReel.Bead
