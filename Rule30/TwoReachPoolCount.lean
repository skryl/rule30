import Rule30.TwoReachPool

/-!
Counting proof only. A prefix on arbitrary inputs also occurs at a
point of the integer triangle X+Y≤H. One step can inspect at most
one register. The actual generator does not construct the triangle,
enumerate programs, or compute the history of any trial input.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Path history chosen)
open Ray (Label State Table)
variable {m h : Nat} {q : Label m} {w : Path m}

theorem length_le {α : Type} [DecidableEq α] {s t : List α}
    (u : s.Nodup) (v : ∀ a ∈ s, a∈t) : s.length≤t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨miss,n⟩ := List.nodup_cons.mp u
    have l := v a List.mem_cons_self
    have b : 0<t.length := List.length_pos_of_mem l
    have g := ih (t:=t.erase a) n (by
      intro z e
      rw [List.mem_erase_of_ne (by intro f;exact miss (f ▸ e))]
      exact v z (List.mem_cons_of_mem _ e))
    rw [List.length_erase_of_mem l] at g
    rw [List.length_cons]
    omega

theorem footprint (p : Table m) (s : State m) (h : Nat) :
    ∃ i j, i+j≤h ∧ ∀ x y, min x i=min s.x i → min y j=min s.y j →
      history p ⟨s.pc,x,y⟩ h=history p s h := by
  induction h generalizing s with
  | zero => exact ⟨0,0,by decide,fun _ _ _ _ => rfl⟩
  | succ h ih =>
    rcases s with ⟨q,a,b⟩
    cases e : p q with
    | incX r =>
      obtain ⟨i,j,l,v⟩ := ih ⟨r,a+1,b⟩
      refine ⟨i,j,by omega,?_⟩
      intro x y g f
      simp only [history,chosen,step,e,List.cons.injEq,true_and]
      exact v (x+1) y (by dsimp at *;omega) f
    | incY r =>
      obtain ⟨i,j,l,v⟩ := ih ⟨r,a,b+1⟩
      refine ⟨i,j,by omega,?_⟩
      intro x y g f
      simp only [history,chosen,step,e,List.cons.injEq,true_and]
      exact v x (y+1) g (by dsimp at *;omega)
    | decX r z =>
      by_cases ea : a=0
      · obtain ⟨i,j,l,v⟩ := ih ⟨z,a,b⟩
        refine ⟨i+1,j,by omega,?_⟩
        intro x y g f
        have ex : x=0 := by dsimp at g;omega
        subst x;subst a
        simp only [history,chosen,step,e,if_pos rfl,List.cons.injEq,true_and]
        exact v _ _ rfl f
      obtain ⟨i,j,l,v⟩ := ih ⟨r,a-1,b⟩
      refine ⟨i+1,j,by omega,?_⟩
      intro x y g f
      have ex : x≠0 := by dsimp at g;omega
      simp only [history,chosen,step,e,if_neg ex,if_neg ea,List.cons.injEq,true_and]
      exact v (x-1) y (by dsimp at *;omega) f
    | decY r z =>
      by_cases eb : b=0
      · obtain ⟨i,j,l,v⟩ := ih ⟨z,a,b⟩
        refine ⟨i,j+1,by omega,?_⟩
        intro x y g f
        have ey : y=0 := by dsimp at f;omega
        subst y;subst b
        simp only [history,chosen,step,e,if_pos rfl,List.cons.injEq,true_and]
        exact v _ _ g rfl
      obtain ⟨i,j,l,v⟩ := ih ⟨r,a,b-1⟩
      refine ⟨i,j+1,by omega,?_⟩
      intro x y g f
      have ey : y≠0 := by dsimp at f;omega
      simp only [history,chosen,step,e,if_neg ey,if_neg eb,List.cons.injEq,true_and]
      exact v x (y-1) g (by dsimp at *;omega)
    | halt =>
      obtain ⟨i,j,l,v⟩ := ih ⟨q,a,b⟩
      refine ⟨i,j,by omega,?_⟩
      intro x y g f
      simp only [history,chosen,step,e,List.cons.injEq,true_and]
      exact v _ _ g f

def triangle : Nat → List (Nat × Nat)
  | 0 => [(0,0)]
  | n+1 => ((List.range (n+2)).map fun x => (x,n+1-x)) ++ triangle n

theorem triangle_mem {x y : Nat} (l : x+y≤h) : (x,y) ∈ triangle h := by
  induction h with
  | zero => simp [triangle,show x=0 by omega,show y=0 by omega]
  | succ h ih =>
    rw [triangle,List.mem_append]
    by_cases e : x+y≤h
    · exact Or.inr (ih e)
    exact Or.inl (List.mem_map.mpr ⟨x,List.mem_range.mpr (by omega),by simp;omega⟩)

theorem area (h : Nat) : (triangle h).length=(h+1)*(h+2)/2 := by
  suffices (triangle h).length*2=(h+1)*(h+2) by omega
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [triangle,List.length_append,List.length_map,List.length_range,Nat.add_mul,ih]
    simp only [Nat.succ_mul,Nat.mul_succ]
    omega

private def words {α : Type} (u : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => cross u (words u n) (fun a f => Fin.cases (motive:=fun _ => α) a f)

private theorem words_len {α : Type} (u : List α) (n : Nat) :
    (words u n).length=u.length^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,cross_len,ih,Nat.pow_succ,Nat.mul_comm]

private theorem words_mem {α : Type} {u : List α} (e : ∀ a, a∈u) {n : Nat} (f : Fin n → α) :
    f ∈ words u n := by
  induction n with
  | zero =>
    rw [words,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have v := cross_mem (fun a t => Fin.cases (motive:=fun _ => α) a t)
      (e (f 0)) (ih (fun i => f i.succ))
    have g : Fin.cases (motive:=fun _ => α) (f 0) (fun i : Fin n => f i.succ)=f := by
      funext i
      exact Fin.cases (by rfl) (fun _ => rfl) i
    dsimp only at v
    rw [g] at v
    exact v

def cap (m h : Nat) := (choices m)^(m+1)*((h+1)*(h+2)/2)

theorem pool_bound (q : Label m) (h : Nat) : (pool q h).length≤cap m h := by
  let f := fun (p : Table m) (xy : Nat × Nat) => history p ⟨q,xy.1,xy.2⟩ h
  let l := cross (words (catalog m) (m+1)) (triangle h) f
  have e : l.length=cap m h := by
    unfold l
    rw [cross_len,words_len,count,area,cap]
  rw [← e]
  apply length_le (distinct q h)
  intro w g
  obtain ⟨d,v⟩ := sound g
  obtain ⟨p,x,y,t⟩ := (feasible_iff _ _).mp v
  have r := (start_trace p ⟨q,x,y⟩ w).mp t
  rw [d] at r
  obtain ⟨i,j,b,u⟩ := footprint p ⟨q,x,y⟩ h
  have z := u (min x i) (min y j) (by simp) (by simp)
  rw [r,← z]
  exact cross_mem f (words_mem complete p)
    (triangle_mem (x:=min x i) (y:=min y j) (by omega))

theorem candidates (q : Label m) (h : Nat) :
    (extend (pool q h)).length≤cap m h*(7*(m+1)) := by
  rw [extend,cross_len,edges_length]
  exact Nat.mul_le_mul_right _ (pool_bound q h)

end Rule30.Two.Reach.Pool
