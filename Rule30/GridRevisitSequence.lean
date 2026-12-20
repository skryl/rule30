import Rule30.GridRevisitWrite

/-!
There are four choices of site and enabled input. Give each choice
its own queue of requests. A visit services the first request for
its choice without changing any earlier write. Some queue must empty.
It follows that one fixed choice can serve every finite request.
-/
namespace Rule30.Grid.Revisit

def Pattern (p : Port) (x y : Row) (gap start : Nat) : List Bool → Prop
  | [] => True
  | d::ds => ∃ t, start≤t ∧ Stroke p x y t d ∧ Pattern p x y gap (t+2+gap) ds

theorem earlier {p : Port} {x y : Row} {gap start stop : Nat} {ds : List Bool}
    (l : start≤stop) (h : Pattern p x y gap stop ds) :
    Pattern p x y gap start ds := by
  cases ds with
  | nil => trivial
  | cons d ds =>
    obtain ⟨t,b,s,g⟩ := h
    exact ⟨t,by omega,s,g⟩

abbrev Request := Port → List Bool

def weight (r : Request) :=
  (r (false,false)).length+(r (false,true)).length+
    (r (true,false)).length+(r (true,true)).length

def takeOne (r : Request) (p : Port) : Request := fun q =>
  if p=q then (r q).tail else r q

theorem less (r : Request) (p : Port) (h : r p≠[]) :
    weight (takeOne r p)<weight r := by
  have f : 0<(r p).length := by cases e : r p with
    | nil => exact False.elim (h e)
    | cons => simp
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [weight,takeOne] <;> omega

variable {x y : Row} {a : Int}

/-- The choice can depend on these four requests. The selected cells,
ordinary inputs, and all past writes are shared across the whole list. -/
theorem serve (h : Live x y a) (e : Shared x y) (gap start : Nat) (r : Request) :
    ∃ p u v, Patch x y u v a ∧ Pattern p u v gap start (r p) := by
  induction eqn : weight r using Nat.strongRecOn generalizing r x y a start with
  | ind n ih =>
    by_cases done : ∃ p,r p=[]
    · obtain ⟨p,g⟩ := done
      exact ⟨p,x,y,Patch.keep _ _ _,by rw [g,Pattern];trivial⟩
    obtain ⟨m,z,t,p,d,l,b,w⟩ := h.stroke e start (fun p => (r p).headD false)
    have c : r p≠[] := fun k => done ⟨p,k⟩
    have f : weight (takeOne r p)<n := by rw [←eqn];exact less r p c
    obtain ⟨q,u,v,i,s⟩ := ih _ f w.toOpen.next (d.shared e) (t+2+gap) _ rfl
    refine ⟨q,u,v,d.join i (by omega),?_⟩
    by_cases eq : p=q
    · subst q
      have g := w.preserve i
      rw [takeOne,if_pos rfl] at s
      cases j : r p with
      | nil => exact False.elim (c j)
      | cons k ks =>
        rw [j] at g s
        exact ⟨t,l,g,s⟩
    rw [takeOne,if_neg eq] at s
    exact earlier (by omega) s

def CanWrite (p : Port) (x y : Row) (a : Int) (gap start : Nat) (ds : List Bool) :=
  ∃ u v, Patch x y u v a ∧ Pattern p u v gap start ds

theorem lower {p : Port} {gap start s : Nat} {ds : List Bool} (l : s≤start)
    (g : CanWrite p x y a gap start ds) : CanWrite p x y a gap s ds := by
  obtain ⟨u,v,d,h⟩ := g
  exact ⟨u,v,d,earlier l h⟩

/-- The same port works for every requested word and lower time bound.
Each finite task may use a different common extension. -/
theorem one_port (h : Live x y a) (e : Shared x y) (gap : Nat) :
    ∃ p, ∀ (start : Nat) (ds : List Bool), CanWrite p x y a gap start ds := by
  apply Classical.byContradiction
  intro no
  have bad (p : Port) : ∃ r : Nat × List Bool, ¬CanWrite p x y a gap r.1 r.2 := by
    apply Classical.byContradiction
    intro g
    exact no ⟨p,fun t ds => Classical.byContradiction fun z => g ⟨(t,ds),z⟩⟩
  let demand (p : Port) := Classical.choose (bad p)
  let time (p : Port) := (demand p).1
  let t := time (false,false)+time (false,true)+time (true,false)+time (true,true)
  obtain ⟨p,u,v,d,s⟩ := serve h e gap t (fun p => (demand p).2)
  have f : time p≤t := by
    rcases p with ⟨b,c⟩
    cases b <;> cases c <;> unfold t <;> omega
  exact Classical.choose_spec (bad p) (lower f ⟨u,v,d,s⟩)

end Rule30.Grid.Revisit
