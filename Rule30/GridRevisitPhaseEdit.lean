import Rule30.GridRevisitPhaseInput

/-!
At tick 8650*n the generated command is on the eastern side. Its
two raw operands are at −6 and −5. Even replacing just those cells
at this late date leaves the command intact. Both outputs follow
the same equations for the new values.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Mux
open HiddenTile HiddenFollow.Phase
open Ruler (frame)

def Armed (x : Row) (p : Bool) :=
  if p then State.low.On x (-1) else ∀r,r<7 → Border (frame x r) (-1) (18+r)

def edit (x : Row) (h l : Bool) : Row := fun i =>
  if i= -6 then h else if i= -5 then l else x i

def prepare (ss : List Slot) (a : Nat) := run (row ss a) (8650*ss.length)

variable {x : Row} {p : Bool} {v : Value}

theorem ready (ss : List Slot) (a : Nat) :
    In (prepare ss a) (-1) (value a) ∧ Armed (prepare ss a) (passed ss) := by
  obtain ⟨b,h⟩ := install ss a
  obtain ⟨t,e,g,z⟩ := b.product
  rw [location] at g z
  rw [length,show 4342*(2*ss.length)=8684*ss.length by omega] at e
  rw [length,show 78*(2*ss.length)=156*ss.length by omega] at g
  have bound := (total ss).1
  have u := (threshold (a:=a+ss.length) h g e bound z).1
  rw [show value (a+ss.length+259*ss.length)=value a by
    apply Fin.ext;change (a+ss.length+259*ss.length)%4=a%4;omega] at u
  constructor
  · intro k d
    have q := u k d
    rw [frame,show endRay ss.length-6+↑k+↑(8650*ss.length:Nat)= -1-6+↑k by
      unfold endRay;omega] at q
    exact q
  rw [Armed,←(total ss).2]
  split
  next f =>
    rw [decide_eq_true_eq] at f
    intro i d
    have q := z i d
    rw [show t=8650*ss.length by omega,frame,
        show endRay ss.length+↑i+↑(8650*ss.length:Nat)= -1+↑i by unfold endRay;omega] at q
    exact q
  next f =>
    have y : dot (pairs ss)≠ss.length := by simpa using f
    intro r d
    obtain ⟨q,w,k⟩ := g (8650*ss.length+r) (by omega)
    refine ⟨q,fun i l => ?_,?_⟩
    · have u := w i l
      rw [frame,show endRay ss.length+↑i+↑(8650*ss.length+r:Nat)= -1+↑i+↑r by
        unfold endRay;omega,run_add] at u
      exact u
    rw [k,pair,pair,show (18+156*ss.length+(8650*ss.length+r))%34=(18+r)%34 by omega]

theorem Armed.edited (q : Armed x p) (h l : Bool) : Armed (edit x h l) p := by
  have a : ∀i, -1≤i → edit x h l i=x i := by
    intro i u
    rw [edit,if_neg (by omega),if_neg (by omega)]
  cases p with
  | true =>
    intro i u
    rw [a _ (by omega)]
    exact q _ u
  | false =>
    intro t u
    obtain ⟨r,g,k⟩ := q t u
    refine ⟨r,fun i v => ?_,k⟩
    rw [Ruler.same a _ _ (by omega)]
    exact g i v

theorem rewrite (q : In x (-1) v) (h l : Bool) :
    In (edit x h l) (-1) (value (operand h l)) := by
  obtain ⟨a,_,_,b,c,d⟩ := read q
  have u := (by decide : ∀h l : Bool,
    let v := bits (value (operand h l))
    v.testBit 0=false ∧ v.testBit 1=h ∧ v.testBit 2=l ∧
    v.testBit 3=false ∧ v.testBit 4=false ∧ v.testBit 5=false) h l
  intro i z
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.trans u.1.symm
  · exact u.2.1.symm
  · exact u.2.2.1.symm
  · exact b.trans u.2.2.2.1.symm
  · exact c.trans u.2.2.2.2.1.symm
  exact d.trans u.2.2.2.2.2.symm

theorem Armed.outcome (g : Armed x p) (q : In x (-1) v) :
    Panel (run x 7) p (hi v) (lo v) := by
  have u : Out (frame x 7) (-1) v p := by
    cases p
    · exact idle q g
    exact fire q g
  exact u

theorem independent (ss : List Slot) (h l h' l' : Bool) :
    let x := prepare ss (operand h l)
    let y := edit x h' l'
    x (-6)=h ∧ x (-5)=l ∧
    (∀i,i≠ -6 → i≠ -5 → y i=x i) ∧
    run y 7 1=(h' ^^ passed ss) ∧ run y 8 1=(h' ^^ (l' && !passed ss)) := by
  obtain ⟨q,g⟩ := ready ss (operand h l)
  have z := read q
  have w := (g.edited h' l').outcome (rewrite q h' l')
  rw [(pins h' l').1,(pins h' l').2] at w
  refine ⟨z.2.1.trans (pins h l).1,z.2.2.1.trans (pins h l).2,
    fun i a b => ?_,w.2.1.trans (Bool.xor_comm _ _),w.use⟩
  rw [edit,if_neg a,if_neg b]

end Rule30.Grid.Revisit.PhaseCounter.Mux
