import Rule30.TwoColumnRegionScale

/-!
The general time bound may be far larger than the physically
needed schedule. A frontier with no live prefixes certifies
completion without evaluating any later stage.
-/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}
open Paths (Path Atom Place beginAt)
variable {q : Label m} {free : Mask m} {w : Path m}

theorem drained (g : front p free q b d=[]) (l : d≤h) : front p free q b h=[] := by
  induction h with
  | zero => rwa [show d=0 by omega] at g
  | succ h ih =>
    by_cases e : d=h+1
    · rwa [e] at g
    rw [front,ih (by omega)]
    rfl

theorem exhausted (g : front p free s.pc b d=[]) (v : covers s b) :
    matchesAt p s (deck p free s b) d := by
  apply solve v
  intro h a
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨w,u,_⟩ := (found p free v h).mpr a
  rw [deck,←selected,drained g l] at u
  contradiction

def fixed (m : Nat) : Mask m := fun _ => false

theorem fixedUse (p : Table m) : use p (fixed m)=Pool.tableOnly p := by
  funext a
  cases a <;> simp [use,fixed,Pool.tableOnly]

theorem feasible (a : viable p (fixed m) q b w=true) : Pool.feasible q w=true := by
  simp only [viable,fixedUse,Bool.and_eq_true,List.any_eq_true] at a
  obtain ⟨⟨⟨_,g⟩,x,_,u⟩,y,_,v⟩ := a
  apply (Pool.feasible_iff q w).mpr
  rw [axis] at u v
  exact ⟨p,x,y,by rw [Pool.split_tests,g,u,v];rfl⟩

def advance (p : Table m) (q : Label m) (b : Nat) (L : List (Path m)) :=
  (Pool.extend L).filter (viable p (fixed m) q b)

theorem advance_eq (p : Table m) (q : Label m) (b : Nat) (L : List (Path m)) :
    advance p q b L=next p (fixed m) q b L := by
  rw [next,←advance]
  exact (List.filter_eq_self.mpr (fun _ l => feasible (List.mem_filter.mp l).2)).symm

def outputs (p : Table m) (q : Label m) (L : List (Path m)) :=
  L.filter (allow p (fixed m) q)

theorem outputs_eq (p : Table m) (q : Label m) (b h : Nat) :
    outputs p q (front p (fixed m) q b h)=jobs p (fixed m) q b h := by
  rw [←selected,select]
  let L := front p (fixed m) q b h
  have f (a : Path m) (u : a∈L) : viable p (fixed m) q b a=true := by
    unfold L at u
    rw [pool] at u
    exact (List.mem_filter.mp u).2
  have e (L : List (Path m)) (f : ∀ a∈L, viable p (fixed m) q b a=true) :
      L.filter (allow p (fixed m) q)=
      ((L.filter (First.eligible q)).filter (allowed q b)).filter (allow p (fixed m) q) := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have v := f a List.mem_cons_self
      specialize ih (fun w k => f w (List.mem_cons_of_mem _ k))
      by_cases e : allow p (fixed m) q a=true
      · simp only [viable, Bool.and_eq_true,List.any_eq_true] at v
        obtain ⟨⟨⟨x,_⟩,i,r,g⟩,j,t,y⟩ := v
        have h1 : First.eligible q a=true := by
          rw [First.eligible,x,Bool.true_and,Pool.possibleRows_iff]
          rw [allow,fixedUse] at e
          exact ⟨p,e⟩
        have h2 : allowed q b a=true := by
          simp only [allowed,Bool.and_eq_true,List.any_eq_true]
          refine ⟨⟨i,r,?_⟩,j,t,?_⟩ <;>
            rw [←axis,Pool.draft,List.all_append,List.all_cons,final_axis] <;> simp [g,y]
        simp only [List.filter_cons,e,h1,h2,if_true,ih]
      cases i : First.eligible q a <;> cases j : allowed q b a <;>
        simp [i,j,e,List.filter_cons,ih]
  exact e L f

end Rule30.Two.Column.Path.Sheet
