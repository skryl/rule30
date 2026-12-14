import Rule30.CompassTriadFive

/-!
Consecutive silent generations give a path through the phase
pairs. Every history long enough passes the corresponding finite
test. No search over tape lengths enters the five-step check.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

variable {T S : Table} {p q a b r : P} {x : State} {u w : Word} {n m : Nat}

def Fits (T S : Table) := ∀ i : P, i≠2 → T.move i=S.move i ∧ T.rule i=S.rule i

theorem copy (k : Fits T S) (c : Clear w) (p : P) :
    finish T p w=finish S p w ∧ out T p w=out S p w := by
  induction w generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    rw [one] at c
    have g := ih c.2 (p+T.move i)
    have h := k i c.1
    simp only [finish,out,child,←h.1,h.2,g.1,g.2,and_self]

theorem test (c : Clear w) (h : Clear (out T p w))
    (g : Clear (out T q (out T p w))) (v : m≤w.length) : trial T p q m=true := by
  induction m generalizing w p q with
  | zero => rfl
  | succ m ih =>
    rcases w with _|⟨i,w⟩
    · simp at v
    rw [one] at c
    rw [out,joined] at h
    rw [out,outJoin,joined] at g
    have a := ih c.2 h.2 g.2 (by simpa using v)
    have t := h.1
    have y := g.1
    unfold Clear at t y
    have f : (!(child T p i).contains 2 && !(out T q (child T p i)).contains 2 &&
        trial T (p+T.move i) (finish T q (child T p i)) m)=true := by
      simp [a,t,y]
    rw [trial,Bool.or_eq_true]
    rcases choose 0 1 _ (by unfold Active;decide) c.1 with rfl|rfl
    · exact .inl f
    exact .inr f

theorem witness (h : First T x n) (v : m+2≤n) :
    Clear (History T x m) ∧ Clear (out T x.1 (History T x m)) ∧
    Clear (out T (step T x).1 (out T x.1 (History T x m))) := by
  rw [spread,spread]
  refine ⟨h.clear (by omega),?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  rw [First] at h
  have f := h.2
  rw [First] at f
  exact ⟨h.2.clear (by omega),f.2.clear (by omega)⟩

theorem exampleTest (h : First T x n) (k : Fits T S) (v : 7≤n) :
    trial S x.1 (step T x).1 5=true := by
  obtain ⟨c,h1,h2⟩ := witness h (show 5+2≤n from v)
  rw [(copy k c x.1).2] at h1 h2
  rw [(copy k h1 _).2] at h2
  exact test c h1 h2 (h.enough (by omega))

def Lively (T : Table) := ∀ i : P, i≠2 → T.move i≠0 ∧ T.rule i≠[]

theorem many (l : Lively T) (c : Clear (List.replicate m a ++ w))
    (h : Clear (out T p (List.replicate m a ++ w))) : m≤2 := by
  by_cases gt : 2<m
  · obtain ⟨j,rfl⟩ : ∃ j, m=j+3 := ⟨m-3,by omega⟩
    simp only [List.replicate_succ,List.cons_append] at c h
    have f := l _ (one.mp c).1
    exact False.elim (triple f.1 f.2 _ _ h)
  omega

theorem maximum (l : Lively T) (g : T.rule a=List.replicate m r)
    (h : First T x n) (k : 5≤n) (v : Active a b) : m≤2 := by
  obtain ⟨c,y,z⟩ := witness h (show 3+2≤n from k)
  by_cases f : a∈History T x 3
  · obtain ⟨u,w,eq⟩ := List.mem_iff_append.mp f
    rw [eq,outJoin,out,child,g,List.map_replicate,joined] at y
    rw [eq,outJoin,out,child,g,List.map_replicate,outJoin,joined] at z
    exact many l y.2 z.2
  have t := List.eq_replicate_of_mem (same v c f)
  have j : History T x 3=List.replicate (History T x 3).length b ++ [] := by
    rw [List.append_nil];exact t
  have len := h.enough (by omega : 3≤n)
  have sm := many l (p:=x.1) (a:=b) (m:=(History T x 3).length) (w:=[])
    (by rw [←j];exact c) (by rw [←j];exact y)
  omega


theorem little (l : Lively T)
    (u : T.rule 0=List.replicate m p) (v : T.rule 1=List.replicate n q)
    {j : Nat} (h : First T x j) (k : 7≤j) :
    (T.rule 0).length≤1 ∧ (T.rule 1).length≤1 := by
  have a := l 0 (by decide)
  have b := l 1 (by decide)
  have d0 : (T.move 0).val≠0 := fun e => a.1 (Fin.ext e)
  have d1 : (T.move 1).val≠0 := fun e => b.1 (Fin.ext e)
  have m1 : m≠0 := fun e => a.2 (by rw [u,e];rfl)
  have n1 : n≠0 := fun e => b.2 (by rw [v,e];rfl)
  have m2 := maximum l u h (by omega) (b:=1) (by unfold Active;decide)
  have n2 := maximum l v h (by omega) (b:=0) (by unfold Active;decide)
  let d : Fin 2 := ⟨(T.move 0).val-1,by omega⟩
  let e : Fin 2 := ⟨(T.move 1).val-1,by omega⟩
  let r : Fin 2 := ⟨m-1,by omega⟩
  let s : Fin 2 := ⟨n-1,by omega⟩
  have fit : Fits T (tiny d e p q r s) := by
    intro i hi
    rcases choose 0 1 i (by unfold Active;decide) hi with rfl|rfl
    · simp only [tiny,if_true,u]
      exact ⟨Fin.ext (by simp only [d,Fin.val_succ];omega),by simp only [r];rw [Nat.sub_add_cancel (by omega : 1≤m)]⟩
    simp only [tiny,if_neg (by decide : (1:P)≠0),v]
    exact ⟨Fin.ext (by simp only [e,Fin.val_succ];omega),by simp only [s];rw [Nat.sub_add_cancel (by omega : 1≤n)]⟩
  by_cases f : 0<r.val+s.val
  · have t := exampleTest h fit k
    rw [five _ _ _ _ _ _ _ _ f] at t
    contradiction
  rw [u,v,List.length_replicate,List.length_replicate]
  simp only [r,s] at f
  omega

end Rule30.Rotor.Front.Pair.Compass.Triad
