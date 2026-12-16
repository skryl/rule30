import Rule30.ForwardLoomBraidTrioTurn

/-! Independent edits at the three input cells preserve the station
format. Independent edits at the two intermediate cells survive reset
without altering the next western control half-line. -/
namespace Rule30.ForwardLoom.Braid.Trio
open Routing.Op (LeftEq)
set_option maxHeartbeats 1000000

def pins (x : Row) (a b c : Bool) := edit (edit (edit x 10 a) 6 b) 0 c
def pair (x : Row) (d p : Bool) := edit (edit x 8 d) 0 p

variable {x y : Row} {a b c d p s : Bool} {m : Mode}

theorem Holds.atCells (h : Holds x a b c) : x 10=a ∧ x 6=b ∧ x 0=c ∧ x 8=true := by
  have g : ∀u v w : Bool,(stored u v w).testBit 10=u ∧ (stored u v w).testBit 6=v ∧
      (stored u v w).testBit 0=w ∧ (stored u v w).testBit 8=true := by decide +kernel
  obtain ⟨i,j,k,t⟩ := g a b c
  exact ⟨(h 10 (by decide)).symm.trans i,(h 6 (by decide)).symm.trans j,
    (h 0 (by decide)).symm.trans k,(h 8 (by decide)).symm.trans t⟩

theorem Holds.set (h : Holds x a b c) (d p s : Bool) : Holds (pins x d p s) d p s := by
  have g : ∀a b c u v w : Bool,∀i : Fin 11,
      (stored a b c).testBit i.val=if i.val=0 then c else if i.val=6 then b else
        if i.val=10 then a else (stored u v w).testBit i.val := by decide +kernel
  intro i l
  have e := g d p s a b c ⟨i,l⟩
  simp only at e
  rw [e,h i l,pins,edit,edit,edit]
  simp only [show (0:Int)=0+↑i ↔ i=0 by omega,show (6:Int)=0+↑i ↔ i=6 by omega,
    show (10:Int)=0+↑i ↔ i=10 by omega]

theorem Holds.changed (h : Holds x a b c) (l : LeftEq x (instruction m p s y)) (u v w : Bool) :
    LeftEq (next (pins x u v w)) y ∧ Holds (next (pins x u v w)) (eval m u v w) p s := by
  apply regenerate _ (h.set u v w)
  intro i f
  rw [pins,edit,edit,edit,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact l _ f

theorem register (h : Block x (live d p)) : x 8=d ∧ x 0=p :=
  ⟨congrArg State.latch h.bits,congrArg State.pin h.bits⟩

theorem replace (h : Block x (live d p)) (u v : Bool) : Block (pair x u v) (live u v) := by
  have g : ∀u v a b : Bool,∀i : Fin 9,(live u v).word.testBit i.val=
      if i.val=0 then v else if i.val=8 then u else (live a b).word.testBit i.val :=
    by decide +kernel
  intro i l
  have e := g u v d p ⟨i,l⟩
  simp only at e
  rw [e,h i l,pair,edit,edit]
  simp only [show (0:Int)=0+↑i ↔ i=0 by omega,show (8:Int)=0+↑i ↔ i=8 by omega]

def diverted (x : Row) (u v : Bool) :=
  view (run (edit (edit (run x 15) 1 u) (-7) v) 12) (-17)

theorem forwarded (l : LeftEq x (instruction m p s y)) (h : Holds x a b c) (u v : Bool) :
    LeftEq (diverted x u v) y ∧ Holds (diverted x u v) u v s := by
  obtain ⟨j,k⟩ := read (m:=m) (p:=p) (y:=(rebuild s).load y) l h
  have e : diverted x u v=resetRow (pair (readRow x) u v) := by
    have f : pair (readRow x) u v=view (edit (edit (run x 15) 1 u) (-7) v) (-7) := by
      funext i
      simp only [pair,edit,readRow,view]
      simp only [show (-7:Int)= -7+i ↔ 0=i by omega,show (1:Int)= -7+i ↔ 8=i by omega]
    funext i
    rw [diverted,f,resetRow,view_run,view,view,view]
    congr 1;omega
  rw [e]
  apply reset _ (replace k u v)
  intro i w
  rw [pair,edit,edit,if_neg (by omega),if_neg (by omega)]
  exact j _ w

theorem actual (l : LeftEq x (instruction m p s y)) (h : Holds x a b c) :
    run x 15 1=eval m a b c ∧ run x 15 (-7)=p ∧ run x 27 (-7)=eval m a b c ∧
      run x 27 (-11)=p ∧ run x 27 (-17)=s ∧ run x 27 (-9)=true := by
  have e := register (read (m:=m) (p:=p) (y:=(rebuild s).load y) l h).2
  exact ⟨e.1,e.2,(regenerate l h).2.atCells⟩

theorem reread {t : Mode} {g j : Bool}
    (l : LeftEq x (instruction m p s (instruction t g j y))) (h : Holds x a b c)
    (u v : Bool) : run (diverted x u v) 15 1=eval t u v s := by
  obtain ⟨w,z⟩ := forwarded (m:=m) (p:=p) (s:=s) (y:=instruction t g j y) l h u v
  exact (actual w z).1

end Rule30.ForwardLoom.Braid.Trio
