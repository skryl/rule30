import Rule30.TwoColumnTransferDate

/-!
An executable filter for finite programmable rows. Each extension
checks the fixed instructions and the operand range before testing
the remaining row constraints. The order of the surviving paths is
unchanged.
-/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}
open Paths (Path Atom Place beginAt)
variable {q : Label m} {free : Mask m} {w : Path m}

theorem axis (a : Bool) (x : Nat) (u : List (Atom m)) :
    u.all (Pool.byAxis a x)=Pool.admit a x u := by
  induction u with
  | nil => rfl
  | cons v u ih => rw [List.all_cons,ih,Pool.axis_cons]

def viable (p : Table m) (free : Mask m) (q : Label m) (b : Nat) (w : Path m) :=
  let u := Pool.tests (beginAt q) w
  First.active w && u.all (use p free) &&
    (List.range b).any (fun x => u.all (Pool.byAxis true x)) &&
    (List.range b).any (fun y => u.all (Pool.byAxis false y))

theorem appendTests (a : Place m) (u v : Path m) :
    ∃ z, Pool.tests a (u++v)=Pool.tests a u++z := by
  induction u generalizing a with
  | nil => exact ⟨Pool.tests a v,rfl⟩
  | cons d u ih =>
    obtain ⟨z,w⟩ := ih (Paths.shift a d)
    exact ⟨z,by simp [Pool.tests,w]⟩

theorem earlier {v : Path m} (h : viable p free q b (w++v)=true) :
    viable p free q b w=true := by
  obtain ⟨z,w⟩ := appendTests (beginAt q) w v
  simp only [viable,First.active,List.all_append,w,Bool.and_eq_true,List.any_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨a,_⟩,d,_⟩,x,l,g,_⟩,y,r,f,_⟩ := h
  exact ⟨⟨⟨a,d⟩,x,l,g⟩,y,r,f⟩

theorem final_axis (a : Bool) (x : Nat) (i : Label m) :
    Pool.byAxis a x (.terminal i)=true := by
  simp [Pool.byAxis,Pool.project,Pool.test]

theorem needed (h : First.eligible q w=true) (v : allowed q b w=true)
    (f : allow p free q w=true) : viable p free q b w=true := by
  simp only [allow,Pool.draft,List.all_append,Bool.and_eq_true] at f
  simp only [allowed,Pool.draft,Bool.and_eq_true,List.any_eq_true] at v
  obtain ⟨⟨x,k,e⟩,y,l,u⟩ := v
  rw [←axis,List.all_append,List.all_cons,final_axis] at e u
  simp only [viable,Bool.and_eq_true,List.any_eq_true]
  exact ⟨⟨⟨((Bool.and_eq_true _ _).mp h).1,f.1⟩,x,k,((Bool.and_eq_true _ _).mp e).1⟩,
    y,l,((Bool.and_eq_true _ _).mp u).1⟩

theorem extend (p : Table m) (free : Mask m) (q : Label m) (b : Nat)
    (L : List (Path m)) :
    (Pool.extend (L.filter (viable p free q b))).filter (viable p free q b)=
      (Pool.extend L).filter (viable p free q b) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases g : viable p free q b a=true
    · simp only [List.filter_cons,g,if_true,Pool.extend,Pool.cross,List.flatMap_cons,
        List.filter_append] at ih ⊢
      rw [ih]
    have z : (((Paths.edges m).map (fun e => a++[e])).filter (viable p free q b))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w h
      obtain ⟨u,k⟩ := List.mem_filter.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
      exact g (earlier k)
    simp only [List.filter_cons,g,if_false,Pool.extend,Pool.cross,List.flatMap_cons,
      List.filter_append,z,List.nil_append] at ih ⊢
    exact ih

end Rule30.Two.Column.Path.Sheet
