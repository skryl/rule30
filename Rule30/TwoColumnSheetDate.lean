import Rule30.TwoColumnSheetHit

/-!
A direct inverse from a single physical hit date to X and Y.
The finite decoder uses the common stage boundaries and the
date formula. It never steps the machine.
-/
namespace Rule30.Two.Column.Path.Six.Gate
open Reach
open First (atStep)
open Ray (Table State Label)
variable {p : Table 5} {x y n h : Nat} {s : State 5}


variable {b t : Nat}

theorem unique (v : Fixed p) {i j : Nat}
    (a : detector.fires (run (install p x y b) i))
    (c : detector.fires (run (install p x y b) j)) : i=j := by
  have e : install p x y b=Sheet.row (Sheet.deck p free ⟨0,x,y⟩ b) (limit b) := by
    rw [loaded]
    exact Sheet.replace (fun _ l => equal v _ _ l)
  rw [e] at a c
  exact Sheet.single a c

theorem window (a : x<b) (c : y<b) (g : detector.fires (run (install transfer x y b) t)) :
    dateAt b (date x y)≤t ∧ t<dateAt b (date x y+1) := by
  obtain ⟨i,e,w,h⟩ := (report literal a c _).mpr (timed x y)
  rw [unique literal g h];exact ⟨e,w⟩

theorem disjoint {i j : Nat} (e : dateAt b i≤t ∧ t<dateAt b (i+1))
    (l : dateAt b j≤t ∧ t<dateAt b (j+1)) : i=j := by
  unfold dateAt Sheet.clock at e l
  rcases Nat.lt_trichotomy i j with v|v|v
  · have := Sheet.mono (fill (layout b) transfer 0 0) (i:=i+1) (j:=j) v
    omega
  · exact v
  have := Sheet.mono (fill (layout b) transfer 0 0) (i:=j+1) (j:=i) v
  omega

def recover (b t : Nat) :=
  (Pool.cross (List.range b) (List.range b) Prod.mk).find? fun xy =>
    let h := date xy.1 xy.2
    decide (dateAt b h≤t ∧ t<dateAt b (h+1))

theorem inverse (a : x<b) (c : y<b) (g : detector.fires (run (install transfer x y b) t)) :
    recover b t=some (x,y) := by
  have w := window a c g
  unfold recover
  generalize e : Pool.cross (List.range b) (List.range b) Prod.mk=L
  have v : (x,y)∈L := e ▸ Pool.cross_mem _ (List.mem_range.mpr a) (List.mem_range.mpr c)
  clear e
  induction L with
  | nil => contradiction
  | cons z L ih =>
    rw [List.find?_cons]
    simp only [decide_eq_true_eq]
    split
    next d =>
      obtain ⟨r,f⟩ := injective (disjoint w (of_decide_eq_true d))
      rw [r,f]
    next d =>
      apply ih
      rcases List.mem_cons.mp v with p|p
      · subst z;exact False.elim ((of_decide_eq_false d) w)
      exact p

theorem sent (a : x<b) (c : y<b) :
    ∃ t, detector.fires (run (install transfer x y b) t) ∧ recover b t=some (x,y) ∧
      ∀ j, detector.fires (run (install transfer x y b) j) → j=t := by
  obtain ⟨i,_,_,g⟩ := (report literal a c _).mpr (timed x y)
  exact ⟨i,g,inverse a c g,fun _ f => unique literal f g⟩

end Rule30.Two.Column.Path.Six.Gate
