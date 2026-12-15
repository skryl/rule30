import Rule30.TwoColumnRouteInput

/-!
A single three-instruction table needs a separate successful path
for every ordered input pair in the square. Consequently the actual
size growth of this shared schedule is quadratic.
-/
namespace Rule30.Two.Column.Path.Route
open Reach
open Ray (Table Label State)
open Paths (history chosen)
variable {m : Nat} {p : Table m} {q r z : Label m} {b : Nat}

def counts (w : Paths.Path m) :=
  (w.countP (fun e => e.1==.decX),w.countP (fun e => e.1==.decY))

private theorem tail_counts (g : p r=.decX r q) (l : p q=.decY r z)
    (y : Nat) : counts (history p ⟨q,0,y⟩ (2*y+1))=(0,y) := by
  induction y with
  | zero => simp [counts,history,chosen,l]
  | succ y ih =>
    rw [show 2*(y+1)+1=2*y+1+1+1 by omega,history,history]
    simp only [step,chosen,g,l,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_pos rfl]
    simp only [counts,Prod.mk.injEq] at ih
    simp [counts,List.countP_cons,ih.1,ih.2]

theorem recover (g : p r=.decX r q) (l : p q=.decY r z)
    (x y : Nat) : counts (history p ⟨r,x,y⟩ (x+2*y+2))=(x,y) := by
  induction x with
  | zero =>
    have a := tail_counts g l y
    simp only [counts,Prod.mk.injEq] at a
    rw [Nat.zero_add,history]
    simp [chosen,step,g,counts,List.countP_cons,a.1,a.2]
  | succ x ih =>
    rw [show x+1+2*y+2=x+2*y+2+1 by omega,history]
    simp only [counts,Prod.mk.injEq] at ih
    simp [chosen,step,g,counts,List.countP_cons,ih.1,ih.2]

theorem area (g : p r=.decX r q) (l : p q=.decY r z) (e : p z=.halt)
    (v : 0<b) : 3*b+b*b≤count r b (3*b) := by
  let f (i : Nat) := history p ⟨r,i%b,i/b⟩ (i%b+2*(i/b)+2)
  have inv (i : Nat) : (counts (f i)).1+b*(counts (f i)).2=i := by
    simp only [f,recover g l]
    exact Nat.mod_add_div i b
  have d : ((List.range (b*b)).map f).Nodup := by
    apply List.Pairwise.map _ _ List.nodup_range
    intro i j n u
    apply n
    rw [← inv i,u,inv]
  have a := length r b (3*b-1)
  rw [show 3*b-1+1=3*b by omega] at a
  rw [a]
  apply Nat.add_le_add_left
  rw [← show ((List.range (b*b)).map f).length=b*b by simp]
  apply Pool.length_le d
  intro w u
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp u
  have y := (Nat.div_lt_iff_lt_mul v).mpr (List.mem_range.mp k)
  have x := Nat.mod_lt i v
  obtain ⟨b1,b2⟩ := First.complete _ _ (long g l e (i%b) (i/b))
  exact List.mem_filter.mpr ⟨First.through_mem.mpr ⟨i%b+2*(i/b)+2,by omega,b1⟩,
    keep (s:=⟨r,i%b,i/b⟩) (p:=p) ⟨x,y⟩ (Bool.and_eq_true _ _ |>.mp b2).2⟩

end Rule30.Two.Column.Path.Route
