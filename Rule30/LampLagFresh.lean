import Rule30.LampLagSelectSites

/-!
The selected substitution restores the earlier value of an actual
written bit. Sites one, three and four use the preceding tick. Site
two uses its blank on the first tick of the preceding round. Both
cases use one row of the unedited history.
-/
namespace Rule30.Quick.LampLag

open LampLoop (alter)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Restore site k of u from the same site of the earlier row v. -/
def restore (k : Int) (v u : Row) : Row := fun j => if j=k then v k else u j

theorem restore_ne (k : Int) (u v : Row) (q : v k≠u k) : restore k v u=alter k u := by
  have a : v k=(!u k) := by cases e : v k <;> cases d : u k <;> simp_all
  funext i
  simp only [restore,alter,a]

theorem restore_eq (k : Int) (u v : Row) (q : v k=u k) : restore k v u=u := by
  funext i
  rw [restore,q]
  split
  · next p => rw [p]
  rfl

variable {x : Nat}

/-- The choice of the third site requires its bit to be high.
The fourth can be chosen only if both it and the third are low. -/
theorem selected (x : Nat) :
    ((plan.result x).val=2 → x.testBit 2=true) ∧
    ((plan.result x).val=3 → x.testBit 2=false ∧ x.testBit 3=false) := by
  cases a : x.testBit 2 <;> cases b : x.testBit 3 <;>
    simp [plan,Plan.result,a,b] <;> repeat' first | split | decide

private theorem restoreThird (v : Row) (g : (gate true).fires v)
    (h : step v 3=true) : v 3≠step v 3 := by
  have a := (gate_iff _ _).mp g
  rw [h]
  change localRule (v 2) (v 3) (v 4)=true at h
  rw [localRule,a.2.2] at h
  intro e
  rw [e] at h
  contradiction

private theorem restoreFourth (v : Row) (g : (gate true).fires v)
    (h : step v 3=false) (j : step v 4=false) (k : step v 5=false) :
    v 4≠step v 4 := by
  have a := (gate_iff _ _).mp g
  rw [j]
  change localRule (v 2) (v 3) (v 4)=false at h
  change localRule (v 3) (v 4) (v 5)=false at j
  change localRule (v 4) (v 5) (v 6)=false at k
  rw [localRule,a.2.2] at h
  intro e
  cases a3 : v 3 <;> cases a5 : v 5 <;> simp_all [localRule]

def site (u : Row) : Int := 1+↑(locate u).val
def whenWritten (u : Row) : Nat := if site u=2 then 1 else 7

private theorem blankSecond (h : Ready x) : run (row x) 1 2=false := by
  change localRule (x.testBit 0) (x.testBit 1) (x.testBit 2)=false
  rw [localRule,h.1]
  cases e : x.testBit 0 with
  | false => rw [h.2 e];rfl
  | true => rfl

/-- The needed previous value is on the same orbit, at the same
site, at most seven ordinary ticks before the comparison. -/
theorem fresh (h : Ready x) (p : Candidate (Quick.next x)) :
    let u := run (row x) 8
    run (row x) (whenWritten u) (site u)≠u (site u) := by
  have g : (gate true).fires (run (row x) 7) :=
    (h.gates true 0 7 (by decide)).mpr ⟨rfl,p.1.2⟩
  have r : site (run (row x) 8)=1+↑(plan.result (Quick.next x)).val := by
    rw [h.pass,site,locate,Plan.row]
  dsimp only
  rw [whenWritten,r]
  have b := (plan.result (Quick.next x)).isLt
  let i := (plan.result (Quick.next x)).val
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by unfold i;omega
  unfold i at d
  rcases d with a|a|a|a <;> rw [a]
  · change run (row x) 7 1≠run (row x) 8 1
    rw [h.pass,(gate_iff _ _).mp g |>.2.1]
    exact fun e => Bool.noConfusion (e.trans p.1.2)
  · change run (row x) 1 2≠run (row x) 8 2
    rw [h.pass,blankSecond h]
    exact fun e => Bool.noConfusion (e.trans (p.1.1.1.trans p.1.2))
  · apply restoreThird _ g
    change run (row x) 8 3=true
    rw [h.pass]
    exact (selected _).1 a
  obtain ⟨e,f⟩ := (selected _).2 a
  have w : (Quick.next x).testBit 4=false := by
    have m := p.2
    simp only [triple,Bool.and_eq_true,Bool.not_eq_true'] at m
    have c := m.1.1
    rw [mark,p.1.2,operand,e,f] at c
    exact c
  apply restoreFourth _ g
  · change run (row x) 8 3=false
    rw [h.pass];exact e
  · change run (row x) 8 4=false
    rw [h.pass];exact f
  change run (row x) 8 5=false
  rw [h.pass];exact w

end Rule30.Quick.LampLag
