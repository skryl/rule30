import Rule30.CompassGrowthCounterRaceInterlockRead

/-!
Simulation extension for the short member of every carry
pair. The ordinary member retains the entire Store relation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Stop (detector)

inductive Rel (p : Nat) : State p → Row → Prop where
  | common {c : State p} {z : Row} (a : Store.Rel p c z) : Rel p c z
  | check (x y i : Nat) (h : carry y) (a : i≤p) (b : i≤x) :
      Rel p (test p i (x-i) y) (run (short p x y) (beginAt i))
  | down {y : Nat} (h : carry y) (i : Nat) (b : i≤y) :
      Rel p (drain p y i) (run (short p p y) (visit p (2+i)))
  | upX {y : Nat} (h : carry y) (i : Nat) (b : i<y) (c : (i+1)%13=0) :
      Rel p (extra p y i) (run (short p p y) (visit p (2+i)+1))

def Move {p : Nat} (c : State p) (z : Row) :=
  ∃ d : Nat,0<d ∧ Rel p c (run z d) ∧ ∀ i<d,¬detector.fires (run z i)

variable {p x y i u v : Nat} {z : Row}

theorem between {c : State p} (l : u<v) (f : Rel p c (run z v))
    (b : ∀ t,u≤t → t<v → ¬detector.fires (run z t)) : Move c (run z u) := by
  refine ⟨v-u,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (by omega)];exact f
  intro t h
  rw [←run_add];exact b _ (by omega) (by omega)

theorem quiet (p y : Nat) (t : Nat) (h : t<visit p (2+y)+3) :
    ¬detector.fires (run (short p p y) t) :=
  fun f => (first p y).2 t h ((Stop.fires _).mp f)

theorem firstStep (c : carry y) (a : i≤p) (b : i≤x) :
    Move (Two.step (program p) (test p i (x-i) y)) (run (short p x y) (beginAt i)) := by
  have h := lagY i
  rw [fromX y a b,branchX,(compare y a b).1,(compare y a b).2]
  by_cases u : i=x ∧ i=p
  · obtain ⟨rfl,rfl⟩ := u
    rw [decide_eq_true rfl,if_pos rfl,if_pos rfl]
    exact between (v:=visit i 2) (by unfold meet at h;unfold visit;omega)
      (.down c 0 (by omega)) (fun t _ l => quiet i y t (by unfold visit at *;omega))
  apply between (v:=meet i+1) (by omega) _ (fun t _ _ f =>
    Cascade.safe _ a b (by omega) ((before _ _ _ (by unfold meet base at *;omega)).mp f))
  by_cases e : i=x
  · subst x
    rw [decide_eq_true rfl,if_pos rfl,decide_eq_false (by omega),if_neg (by decide)]
    refine .common (.stop _ _ ⟨22,?_⟩)
    rw [←run_add,show meet i+1+22=meet i+23 by omega,before _ _ _ (by unfold meet base;omega)]
    exact (Stop.fires _).mpr (Cascade.low _ (by omega)).1
  rw [decide_eq_false e,if_neg (by decide)]
  by_cases g : i=p
  · subst i
    rw [decide_eq_true rfl,if_pos rfl]
    refine .common (.stop _ _ ⟨33,?_⟩)
    rw [←run_add,show meet p+1+33=meet p+34 by omega,before _ _ _ (by omega)]
    exact (Stop.fires _).mpr (Cascade.high _ (by omega)).1
  rw [decide_eq_false g,if_neg (by decide),Nat.sub_sub]
  exact .check x y (i+1) c (by omega) (by omega)

theorem downStep (p : Nat) (c : carry y) (b : i≤y) :
    Move (Two.step (program p) (drain p y i)) (run (short p p y) (visit p (2+i))) := by
  have f := marker p b
  rw [fromY p c b,fromDrain,f.1]
  by_cases h : i=y
  · subst i
    rw [decide_eq_true rfl,if_pos rfl,if_neg (Nat.ne_of_gt (terminal c).1),f.2 rfl,if_pos rfl]
    apply between (v:=visit p (2+y)+1) (by omega) _ (fun t _ l => quiet p y t (by omega))
    refine .common (.stop _ _ ⟨2,?_⟩)
    rw [←run_add,show visit p (2+y)+1+2=visit p (2+y)+3 by omega]
    exact (Stop.fires _).mpr (first p y).1
  rw [decide_eq_false h,if_neg (by decide)]
  by_cases q : (i+1)%13=0
  · rw [if_pos q]
    exact between (v:=visit p (2+i)+1) (by omega) (.upX c i (by omega) q)
      (fun t _ l => quiet p y t (by unfold visit at *;omega))
  rw [if_neg q]
  exact between (v:=visit p (2+(i+1))) (by unfold visit;omega) (.down c (i+1) (by omega))
    (fun t _ l => quiet p y t (by unfold visit at *;omega))

theorem extraStep (p : Nat) (c : carry y) (b : i<y) (h : (i+1)%13=0) :
    Move (Two.step (program p) (extra p y i)) (run (short p p y) (visit p (2+i)+1)) := by
  rw [extra_step _ _ _ h]
  exact between (v:=visit p (2+(i+1))) (by unfold visit;omega) (.down c (i+1) (by omega))
    (fun t _ l => quiet p y t (by unfold visit at *;omega))

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
