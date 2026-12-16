import Rule30.ForwardLoomBraidRelayTurn

/-! A stored value and an incoming value are independent single cells.
The moving read gate emits its answer at physical site 2. The reset
moves it into the regenerated station and clears the former latch. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Routing.Op (LeftEq)

def pins (x : Row) (d b : Bool) := edit (edit x 13 d) 0 b

variable {x y : Row} {d b s : Bool} {m : Mode}

theorem Holds.atCells (h : Holds x d b) : x 13=d ∧ x 0=b ∧ x 8=false := by
  have g : ∀u v : Bool,(stored u v).testBit 13=u ∧ (stored u v).testBit 0=v ∧
      (stored u v).testBit 8=false := by decide +kernel
  obtain ⟨i,j,k⟩ := g d b
  exact ⟨(h 13 (by decide)).symm.trans i,(h 0 (by decide)).symm.trans j,
    (h 8 (by decide)).symm.trans k⟩

theorem Holds.set (h : Holds x d b) (a c : Bool) : Holds (pins x a c) a c := by
  have g : ∀a b u v : Bool,∀i : Fin 15,
      (stored a b).testBit i.val=if i.val=0 then b else if i.val=13 then a else
        (stored u v).testBit i.val := by decide +kernel
  intro i l
  have e := g a c d b ⟨i,l⟩
  simp only at e
  rw [e,h i l,pins,edit,edit]
  simp only [show (0:Int)=0+↑i ↔ i=0 by omega,show (13:Int)=0+↑i ↔ i=13 by omega]

theorem Holds.changed (h : Holds x d b) (l : LeftEq x (instruction m s y)) (a c : Bool) :
    LeftEq (next (pins x a c)) y ∧ Holds (next (pins x a c)) (m.eval a c) s := by
  apply regenerate _ (h.set a c)
  intro i u
  rw [pins,edit,edit,if_neg (by omega),if_neg (by omega)]
  exact l _ u

theorem register (h : Block x (live d)) : x 8=d := congrArg State.latch h.bits

theorem replace (h : Block x (live d)) (v : Bool) : Block (edit x 8 v) (live v) := by
  have g : ∀a b : Bool,∀i : Fin 9,(live a).word.testBit i.val=
      if i.val=8 then a else (live b).word.testBit i.val := by decide +kernel
  intro i u
  have e := g v d ⟨i,u⟩
  simp only at e
  rw [e,h i u,edit]
  split <;> split <;> first | rfl | omega

theorem forwarded (l : LeftEq x (instruction m s y)) (h : Holds x d b) (v : Bool) :
    let X := edit (run x 17) 2 v
    let Z := view (run X 12) (-16)
    LeftEq Z y ∧ Holds Z v s := by
  obtain ⟨j,k⟩ := read (m:=m) (y:=(rebuild s).load y) l h
  have e : view (run (edit (run x 17) 2 v) 12) (-16)=resetRow (edit (readRow x) 8 v) := by
    have u : edit (readRow x) 8 v=view (edit (run x 17) 2 v) (-6) := by
      funext i
      simp only [edit,readRow,view]
      split <;> split <;> first | rfl | omega
    funext i
    rw [u,resetRow,view_run,view,view,view]
    congr 1;omega
  dsimp only
  rw [e]
  apply reset _ (replace k v)
  intro i u
  rw [edit,if_neg (by omega)]
  exact j _ u

theorem actual (l : LeftEq x (instruction m s y)) (h : Holds x d b) :
    run x 17 2=m.eval d b ∧ run x 29 (-3)=m.eval d b ∧
      run x 29 (-16)=s ∧ run x 29 (-8)=false := by
  have e := (read (m:=m) (y:=(rebuild s).load y) l h).2
  exact ⟨register e,(regenerate l h).2.atCells⟩

end Rule30.ForwardLoom.Braid.Relay
