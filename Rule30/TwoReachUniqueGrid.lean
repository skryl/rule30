import Rule30.TwoReachLocal

/-!
Every OR used by the local recurrence has at most one true summand
on all program/input valuations. The second half of an unselected
split can start at a displacement that would give a negative counter.
Even there its outgoing edge is unique.
-/
namespace Rule30.Two.Reach.Unique
open Paths (Atom Move Place read)
open Pulse.Five (Formula)
open Ray (Label State Table)

variable {m k n x y : Nat} {a b c : Place m} {p : Table m}

theorem labels_distinct (m : Nat) : (Paths.labels m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj l
  simp only [Paths.labels,List.getElem_ofFn]
  intro e
  exact Nat.ne_of_lt l (congrArg Fin.val e)

theorem vertices_distinct (m h : Nat) : (vertices m h).Nodup := by
  rw [vertices,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro q _
    rw [List.pairwise_flatMap]
    constructor
    · intro i _
      apply List.Pairwise.map _ _ List.nodup_range
      intro j k ne e
      simp at e
      exact ne (by omega)
    apply List.Pairwise.imp _ List.nodup_range
    intro i j ne a u b v e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    simp at e
    exact ne (by omega)
  apply List.Pairwise.imp _ (labels_distinct m)
  intro q r ne a u b v e
  obtain ⟨_,_,u⟩ := List.mem_flatMap.mp u
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp v
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
  exact ne (congrArg Place.pc e)

theorem midpoints_distinct (a : Place m) (i j : Nat) (z : Option (Place m)) :
    (Local.midpoints a i j z).Nodup := by
  apply List.Pairwise.filter
  apply List.Pairwise.map _ _ (vertices_distinct m i)
  rintro ⟨q,b,c⟩ ⟨r,d,e⟩ ne eq
  simp [Local.translate] at eq
  exact ne (by simp [eq])

def snap (a : Place m) (x y : Nat) : State m := ⟨a.pc,(x+a.dx).toNat,(y+a.dy).toNat⟩

theorem edge_iff (p : Table m) (x y : Nat) (a : Place m) (e : Paths.Edge m) :
    (Paths.lookup p a.pc e=true ∧ read p x y (Paths.flag a e.1)=true) ↔
      e=Paths.chosen p (snap a x y) := by
  let s := snap a x y
  have u : Paths.Realizes (Paths.beginAt a.pc) s s.x s.y := by
    simp [Paths.Realizes,Paths.beginAt,s,snap]
  have v : read p x y (Paths.flag a e.1)=read p s.x s.y (Paths.flag (Paths.beginAt a.pc) e.1) := by
    rcases e with ⟨d,r⟩
    cases d <;> simp [Paths.read,Paths.flag,Paths.beginAt,s,snap] <;> omega
  rw [v]
  exact u.valid p e

theorem arc_iff (p : Table m) (x y : Nat) (a b : Place m) (d : Move) :
    (arc a b d).eval (read p x y)=true ↔
      Paths.shift a (d,b.pc)=b ∧ (d,b.pc)=Paths.chosen p (snap a x y) := by
  by_cases h : Paths.shift a (d,b.pc)=b
  · simp only [arc,if_pos h,Formula.eval,Bool.and_eq_true,h,if_true,true_and]
    exact edge_iff p x y a (d,b.pc)
  simp [arc,h,Formula.eval]

theorem nextLabel_iff {q : Label m}
    (v : (Local.nextLabel a q).eval (read p x y)=true) :
    q=(Paths.chosen p (snap a x y)).2 := by
  rw [Local.nextLabel,some_eval] at v
  obtain ⟨d,_,w⟩ := v
  rw [Formula.eval,Bool.and_eq_true] at w
  exact congrArg Prod.snd ((edge_iff p x y a (d,q)).mp w)

theorem adjacent_iff (v : (adjacent a b).eval (read p x y)=true) :
    b=Paths.shift a (Paths.chosen p (snap a x y)) := by
  rw [adjacent,some_eval] at v
  obtain ⟨d,_,w⟩ := v
  obtain ⟨g,e⟩ := (arc_iff _ _ _ _ _ _).mp w
  rw [← e,g]

private theorem base_unique
    (u : (Local.base n a (some b)).eval (read p x y)=true)
    (v : (Local.base n a (some c)).eval (read p x y)=true) : b=c := by
  by_cases h : n=0
  · simp only [Local.base,short,if_pos h] at u v
    split at u <;> split at v <;> simp_all [Formula.eval]
  simp only [Local.base,short,if_neg h] at u v
  exact (adjacent_iff u).trans (adjacent_iff v).symm

theorem unique
    (u : (Local.go k n a (some b)).eval (read p x y)=true)
    (v : (Local.go k n a (some c)).eval (read p x y)=true) : b=c := by
  induction k generalizing n a b c with
  | zero => exact base_unique u v
  | succ k ih =>
    by_cases h : n≤1
    · simp only [Local.go,if_pos h] at u v
      exact base_unique u v
    rw [Local.go,if_neg h,some_eval] at u v
    obtain ⟨r,_,u⟩ := u
    obtain ⟨s,_,v⟩ := v
    rw [Formula.eval,Bool.and_eq_true] at u v
    have e : r=s := ih u.1 v.1
    subst s
    exact ih u.2 v.2

end Rule30.Two.Reach.Unique
