import Rule30.CompassTriadPairs

/-!
A mixed list of child residues leaves at most one permitted
incoming phase. With the other rule deleting, every silent output
is a concatenation of copies of one fixed word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

def Mixed (u : Word) := ∃ i∈u, ∃ j∈u, i≠j

inductive Copies (u : Word) : Word → Prop
  | nil : Copies u []
  | cons {v : Word} : Copies u v → Copies u (u++v)

variable {T : Table} {p q a b : P} {w u z : Word} {n : Nat} {x : State}

theorem plain (h : ¬Mixed w) : ∃ n r, w=List.replicate n r := by
  by_cases m : w=[]
  · exact ⟨0,0,m⟩
  obtain ⟨i,g⟩ := List.exists_mem_of_ne_nil _ m
  exact ⟨_,i,List.eq_replicate_of_mem (fun j hj =>
    Classical.byContradiction fun a => h ⟨j,hj,i,g,a⟩)⟩

set_option synthInstance.maxSize 4096 in
theorem only (i j p q : P) (v : i≠j) (a : p+i≠2) (b : p+j≠2)
    (c : q+i≠2) (d : q+j≠2) : p=q := by
  decide +revert

theorem unique (h : Mixed (T.rule b))
    (c : Clear (child T p b)) (d : Clear (child T q b)) : p=q := by
  obtain ⟨i,hi,j,hj,f⟩ := h
  exact only i j _ _ f (absent c hi) (absent c hj) (absent d hi) (absent d hj)

theorem entrance (h : Mixed (T.rule b)) (u : b∈w)
    (c : Clear (out T p w)) (d : Clear (out T q w)) : p=q := by
  induction w generalizing p q with
  | nil => contradiction
  | cons i w ih =>
    rw [out,joined] at c d
    rcases List.mem_cons.mp u with rfl|f
    · exact unique h c.1 d.1
    exact cancel _ _ _ (ih f c.2 d.2)

theorem generation (v : Active a b) (e : T.rule a=[]) (h : Mixed (T.rule b))
    (f : Clear (child T q b)) (c : Clear w) (d : Clear (out T p w)) :
    Copies (child T q b) (out T p w) := by
  induction w generalizing p with
  | nil => exact .nil
  | cons i w ih =>
    rw [one] at c
    rw [out,joined] at d
    rw [out]
    have g := ih c.2 d.2
    rcases choose _ _ _ v c.1 with r|r
    · rw [r,(no ..).mpr e,List.nil_append]
      rw [r] at g
      exact g
    subst i
    have y := unique h d.1 f
    rw [y] at g ⊢;exact Copies.cons g

theorem Copies.head (h : Copies w u) (ne : u≠[]) : ∃ z, u=w++z ∧ Copies w z := by
  cases h with
  | nil => contradiction
  | cons t => exact ⟨_,rfl,t⟩

theorem Copies.mem (h : Copies w u) (f : b∈u) : b∈w := by
  induction h with
  | nil => contradiction
  | cons _ ih => exact (List.mem_append.mp f).elim id ih

theorem Copies.cycle (h : Copies w u) (c : Clear w)
    (e : finish T p w=p) (d : Clear (out T p w)) :
    Clear u ∧ finish T p u=p ∧ Clear (out T p u) := by
  induction h with
  | nil => exact ⟨blank,rfl,blank⟩
  | cons _ ih =>
    rw [joined,finishJoin,outJoin,e,joined]
    exact ⟨⟨c,ih.1⟩,ih.2.1,d,ih.2.2⟩

theorem parent (v : Active a b) (e : T.rule a=[])
    (c : Clear w) (d : Clear (out T p w)) (ne : out T p w≠[]) :
    ∃ q, Clear (child T q b) := by
  induction w generalizing p with
  | nil => exact False.elim (ne rfl)
  | cons i w ih =>
    rw [one] at c
    rw [out,joined] at d
    rcases choose _ _ _ v c.1 with r|r
    · subst i
      rw [out,(no ..).mpr e,List.nil_append] at ne
      exact ih c.2 d.2 ne
    subst i
    exact ⟨p,d.1⟩


theorem looping (v : Active a b) (e : T.rule a=[]) (h : Mixed (T.rule b))
    (f : Clear (child T q b)) (l : Copies (child T q b) x.2)
    (g : First T x (n+3)) : False := by
  have ne := g.nonempty
  have y := g
  rw [First] at y
  have y1 := y.2
  have ne1 := y1.nonempty
  rw [First] at y1
  have y2 := y1.2
  rw [First] at y2
  have z := generation v e h f y.1 (p:=x.1) y1.1
  have inx : b∈x.2 := by
    apply Classical.byContradiction
    intro k
    exact ne1 (vanish e (same (flip v) y.1 k) _)
  have start := l.mem inx
  obtain ⟨u,u1,u2⟩ := l.head ne
  obtain ⟨t,t1,_⟩ := z.head ne1
  have a0 : Clear (out T x.1 x.2) := y1.1
  have a1 : Clear (out T (step T x).1 (out T x.1 x.2)) := y2.1
  rw [u1,outJoin,joined] at a0
  rw [t1,outJoin,joined] at a1
  have recurs : finish T x.1 (child T q b)=x.1 := by
    by_cases nil : u=[]
    · have k : x.1=finish T x.1 x.2 := entrance h start a0.1 a1.1
      rw [u1,nil,List.append_nil] at k
      exact k.symm
    obtain ⟨t,g,_⟩ := u2.head nil
    have d := a0.2
    rw [g,outJoin,joined] at d
    exact entrance h start d.1 a0.1
  let I := fun s : State => s.1=x.1 ∧ Copies (child T q b) s.2
  apply avoid I _ ⟨rfl,l⟩ g
  rintro ⟨p,w⟩ ⟨k,o⟩
  change p=x.1 at k
  subst p
  obtain ⟨r,s,t⟩ := o.cycle f recurs a0.1
  exact ⟨r,s,generation v e h f r t⟩

theorem repeated (v : Active a b) (e : T.rule a=[]) (h : Mixed (T.rule b))
    (g : First T x n) : n≤3 := by
  by_cases gt : 3<n
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
    rw [First] at g
    have f := g.2
    rw [First] at f
    obtain ⟨q,t⟩ := parent v e g.1 (p:=x.1) f.1 g.2.nonempty
    exact False.elim (looping v e h t (generation v e h t g.1 f.1) g.2)
  omega


theorem deleting (v : Active a b) (e : T.rule a=[])
    (h : First T x n) : n≤fuel x.2.length := by
  have large := plenty x.2.length
  by_cases mix : Mixed (T.rule b)
  · have := repeated v e mix h
    omega
  obtain ⟨m,r,g⟩ := plain mix
  by_cases z : T.move b=0
  · have := stationary v e z g h
    have := runCount x.2
    omega
  by_cases l : n<3
  · omega
  obtain ⟨i,ei⟩ : ∃ i, n=i+3 := ⟨n-3,by omega⟩
  subst n
  have sm := atMost v e z g h
  by_cases q : m=2
  · subst m
    exact paired v e z g h
  exact small v (by rw [e];decide) (by rw [g,List.length_replicate];omega) h

end Rule30.Rotor.Front.Pair.Compass.Triad
