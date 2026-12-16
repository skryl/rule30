import Rule30.ForwardLoomBraidCascadeResume

/-! For any finite patch and arbitrary exteriors, all three earlier
samples can separately change the later one in the same context. -/
namespace Rule30.ForwardLoom.Braid.Cascade

def From (x y : Row) (j : Int) := ∀i,j≤i → x i=y i

theorem From.after {x y : Row} {j : Int} (h : From x y j) (t : Nat) :
    From (run x t) (run y t) (j+t) := by
  intro i u
  apply light_cone
  intro k l _
  exact h k (by omega)

theorem From.set {x y : Row} {j : Int} (h : From x y j) (i : Int) (v : Bool) :
    From (edit x i v) (edit y i v) j := by
  intro k u
  rw [edit,edit,h _ u]

theorem From.response {x y : Row} (h : From x y (-54)) (u v w : Bool) :
    amended x u v w=amended y u v w := by
  have a := (h.after 9).set 1 u
  have b := (a.after 13).set (-9) v
  have c := (b.after 13).set (-19) w
  exact c.after 4 (-15) (by decide)

theorem finiteContact {x : Row} {p : Plan} {k n : Nat} (h : Contains x p n)
    (l : k+5≤n) (t : Trigger p k) (u v w : Bool) :
    amended (atTurn x (k+2)) u v w=result u v w := by
  have z : From (atTurn x (k+2)) (atTurn (board p x) (k+2)) (-54) := by
    intro i f
    apply light_cone
    intro j r _
    unfold site at r
    exact agrees h j (by omega)
  exact (z.response u v w).trans (contact p x k t u v w).2.2.2.1

theorem finiteWitness {x : Row} {p : Plan} {k n : Nat} (h : Contains x p n)
    (l : k+5≤n) (t : Trigger p k) :
    let z := atTurn x (k+2)
    run x (13*k+35) (site k-19)=false ∧
    run x (13*k+48) (site k-29)=true ∧
    run x (13*k+61) (site k-39)=true ∧
    run x (13*k+65) (site k-35)=true ∧
    amended z true true true=false ∧ amended z false false true=false ∧
      amended z false true false=false := by
  have a := finiteFirst (k:=k) h (by omega)
  have b := finiteFirst (k:=k+1) h (by omega)
  have c := finiteFirst (k:=k+2) h (by omega)
  have d := finiteSecond (k:=k) h l
  have changeSite (i : Nat) : site (k+i)=site k-10*↑i := by unfold site;omega
  rw [show 13*(k+1)+35=13*k+48 by omega,changeSite,
    show site k-10*↑(1:Nat)-19=site k-29 by omega] at b
  rw [show 13*(k+2)+35=13*k+61 by omega,changeSite,
    show site k-10*↑(2:Nat)-19=site k-39 by omega] at c
  have f := finiteContact h l t
  obtain ⟨u,v,w,q,r⟩ := t
  simp only [show k+1+1=k+2 by omega,show k+1+2=k+3 by omega,show k+2+1=k+3 by omega,
    show k+2+2=k+4 by omega,u,v,w,q,r] at a b c d
  exact ⟨a.trans (by decide),b.trans (by decide),c.trans (by decide),d.trans (by decide),
    (f true true true).trans sensitive.2.1,(f false false true).trans sensitive.2.2.1,
    (f false true false).trans sensitive.2.2.2⟩

theorem retainedGate (u v : Bool) : result u v true=(!u && v) := by
  cases u <;> cases v <;> decide

end Rule30.ForwardLoom.Braid.Cascade
