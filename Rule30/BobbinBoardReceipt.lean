import Rule30.BobbinBoardPoint

/-! On equality the X written at the decision traverses the FIFO.
Its high is the very last productive head. It writes one zero
before the last five silent commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
open Mark (thirds)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option Elab.async false

variable (u : Pairs)

theorem blankPairs (h : same u) :
    children (u.flatMap thirds)=List.replicate (20*u.length) false := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨a,b⟩ := x
    change a::u.map Prod.fst=b::u.map Prod.snd at h
    obtain ⟨rfl,e⟩ := List.cons.inj h
    rw [List.flatMap_cons,joined,ih e,List.length_cons,Nat.mul_succ]
    cases a <;> rfl

theorem clear (n : Nat) (q : Digit) (v : Word) :
    scan q (List.replicate (20*n) false++v)=scan q v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d : ∀ a : Digit,scan a (List.replicate 20 false)=⟨a,[]⟩ := by decide
    rw [Nat.mul_succ,show List.replicate (20*n+20) false=
       List.replicate 20 false++List.replicate (20*n) false from rfl,
       List.append_assoc,scan.append,d]
    exact ih

theorem pass (h : same u) :
    scan (phase (index u.length+1)) (margin u)=⟨2,[3]⟩ := by
  have p : phase (index u.length+1)=3 := by
    apply Fin.ext
    change (index u.length+1)%5=3
    unfold index
    omega
  rw [p,margin,back,blankPairs u h,show List.replicate (20*u.length+4) false=
    List.replicate 4 false++List.replicate (20*u.length) false from rfl,
    List.append_assoc,scan.append]
  change scan 2 (List.replicate (20*u.length) false++_)=_
  rw [clear,scan.append,clear]
  rfl

theorem born (h : same u) :
    line source (input u) (index u.length+1)=margin u++X := by
  have d := date u
  rw [(Mark.bound u).2.mpr h] at d
  rw [show index u.length+1=cursor u+19 by omega]
  exact paid u

theorem residue (h : same u) :
    (read (input u) (index u.length+1)).ones=[3,3] := by
  rw [read,born u h,scan.append,pass u h]
  rfl

theorem postWidth (h : same u) :
    (line source (input u) (index u.length+1)).length=width u.length+4 := by
  have d := sizeAt u h
  rw [arrived u h,List.length_cons] at d
  rw [born u h,List.length_append,show X.length=5 from rfl]
  omega

theorem receipt (h : same u) :
    let i := index u.length+width u.length
    line source (input u) i=X++[false] ∧
    line source (input u) (i+1)=P ∧ table source (i+1)=[false] ∧
    line source (input u) (i+2)=List.replicate 5 false := by
  have d := sizeAt u h
  rw [arrived u h,List.length_cons] at d
  have q := sweep (born u h)
  rw [pass u h,show index u.length+1+(margin u).length=index u.length+width u.length by omega] at q
  let i := index u.length+width u.length
  have g : table source (i+1)=[false] := by
    change birth (phase (i+1))=_
    have p : phase (i+1)=3 := by
      apply Fin.ext
      change (i+1)%5=3
      unfold i index width
      omega
    rw [p]
    rfl
  have y : line source (input u) (i+1)=P := by rw [tick,q];rfl
  exact ⟨q,y,g,by rw [show i+2=i+1+1 from rfl,tick,y,g];rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
