import Rule30.Quad.GliderStream

/-! The wire repeats a physical conditional write on each fresh
track tile. Its boundary has one live bit. Replacing this bit alone
would redirect every later reading and conditional write. -/
namespace Rule30.Quad.Glider.Courier
open Packet Ruler

variable {x : Row} {j : Int} {q : Bool}

private theorem repeatedCheck (q : Bool) :
    word.testBit 561=true ∧ (feed 562 word q 32).testBit 559=false ∧
    (feed 562 word q 32).testBit 560=false := by
  decide +revert +kernel

theorem Track.fresh (h : Track x j 0) (k : Port x j q) :
    x (j-1)=true ∧ frame x 31 (j-1)=true ∧ frame x 32 (j-1)=(!q) ∧
    frame x 33 (j-3)=(!q) ∧
    ∀ v : Bool,frame (set (frame x 32) (j-1) v) 1 (j-3)=v := by
  have a := h 0
  rw [show slot j 0=j-562 by unfold slot;omega] at a
  have y : Has x (j-562) 562 word := a.replace (Nat.le_refl _) (by decide +kernel)
  have z : Port x (j-562+↑(562:Nat)) q := by
    rw [show j-562+↑(562:Nat)=j by omega]
    exact k
  have v := z.lower y (t:=32) (by decide)
  obtain ⟨s,b,c⟩ := repeatedCheck q
  have u : x (j-1)=true := by
    rw [show j-1=j-562+↑(561:Nat) by omega]
    exact (y 561 (by decide)).symm.trans s
  have r : frame x 32 (j-3)=false := by
    rw [show j-3=j-562+↑(559:Nat) by omega]
    exact (v 559 (by decide)).symm.trans b
  have e : frame x 32 (j-2)=false := by
    rw [show j-2=j-562+↑(560:Nat) by omega]
    exact (v 560 (by decide)).symm.trans c
  have w := k.land.2.2.2
  rw [u] at w
  have value : frame x 32 (j-1)=(!q) := w.trans (by cases q <;> decide)
  refine ⟨u,k.land.1.trans u,value,?_,?_⟩
  · rw [show 33=32+1 by decide,add,Courier.tick,r,show j-3+1=j-2 by omega,
      show j-3+2=j-1 by omega,e,value]
    simp [localRule]
  intro input
  rw [Courier.tick,show j-3+1=j-2 by omega,show j-3+2=j-1 by omega]
  simp [set,show j-3≠j-1 by omega,show j-2≠j-1 by omega,r,e,localRule]

theorem Track.recurring (h : Track x j 0) (k : Port x j q) (i : Nat) :
    let y := frame x (424*i)
    let b := j-562*↑i
    y (b+45)=q ∧ y (b-1)=true ∧ frame y 31 (b-1)=true ∧
    frame y 32 (b-1)=(!q) ∧ frame y 33 (b-3)=(!q) := by
  obtain ⟨r,s⟩ := h.send k i
  obtain ⟨a,b,c,d,_⟩ := r.fresh s
  exact ⟨s.bit,a,b,c,d⟩

private theorem changeCheck (q v : Bool) : agree 45 (mark q) (mark v)=true := by
  decide +revert +kernel

theorem Port.replace (h : Port x j q) (v : Bool) : Port (set x (j+45) v) j v := by
  have same := Has.replace h (by decide) (changeCheck q v)
  intro i hi
  by_cases e : i=45
  · rw [e,set,if_pos (by omega)]
    cases v <;> decide
  rw [set,if_neg (by omega)]
  exact same i (by omega)

/-- Diagnostic. The marker carries a literal single bit at a
regenerated boundary. No other preparation changes with v. -/
theorem Track.redirect (h : Track x j 0) (k : Port x j q) (v : Bool) (i : Nat) :
    let y := set x (j+45) v
    Port (frame y (424*i)) (j-562*↑i) v ∧
      frame (frame y (424*i)) 32 (j-562*↑i-1)=(!v) := by
  have a : Track (set x (j+45) v) j 0 := h.replace (by
    intro n hn
    rw [set,if_neg (by omega)])
  obtain ⟨u,w⟩ := a.send (k.replace v) i
  exact ⟨w,(u.fresh w).2.2.1⟩

theorem forever (ops : List Op) (a b : Bool) (i : Nat) :
    let z := result (!(a || b)) ops
    let t := delay ops+424*i
    let d := originAt ops-48*↑(pad ops).length-562*↑i
    let y := frame (seed ops a b) t
    y (d+45)=z ∧ y (d-1)=true ∧ frame y 31 (d-1)=true ∧
    frame y 32 (d-1)=(!z) ∧ frame y 33 (d-3)=(!z) := by
  obtain ⟨u,v⟩ := release ops a b
  have w := u.recurring v i
  dsimp only at w ⊢
  rw [←add] at w
  exact w

theorem unary (f : Bool → Bool) : ∃ g : Op,∀ q,g.eval q=f q := by
  refine ⟨⟨!f true,decide (f false=f true),false⟩,?_⟩
  intro q
  cases q <;> unfold Op.eval <;> dsimp only <;> cases f false <;> cases f true <;> decide

end Rule30.Quad.Glider.Courier
