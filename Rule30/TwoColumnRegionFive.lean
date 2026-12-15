import Rule30.TwoColumnRegionInput

/-!
Every rank with at most five running labels qualifies. This
criterion applies without any bound on the number of ranks.
-/
namespace Rule30.Two.Column.Path.Region
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {b h i t n : Nat}
variable {r : Rank m}

def few (p : Table m) :=
  ∀ l : List (Label m), l.Nodup → (∀ q∈l, p q≠.halt) → l.length≤5

theorem few.reverse (f : few p) : few (swapped p) := by
  intro l u h
  apply f l u
  intro i e k
  exact h i e (by simp [swapped,k])

theorem exits (u : ¬closed p) : ∃ s, ¬stopped p s ∧ stopped p (step p s) := by
  apply Classical.byContradiction
  intro v
  exact u (fun s g h => v ⟨s,g,h⟩)

theorem inc (u : ¬Blind.terminal p) : ∃ q i, p q=.incY i ∧ Blind.live p q := by
  apply Classical.byContradiction
  intro v
  apply u
  intro q i g
  apply Classical.byContradiction
  intro l
  exact v ⟨q,i,g,by simp [g],fun _ e => by simp [stopped,step,e,g,l]⟩

theorem split (u : ¬Blind.blind p) :
    ∃ q i j, p q=.decX i j ∧ i≠j ∧ Blind.live p q := by
  apply Classical.byContradiction
  intro v
  apply u
  intro q i j g
  by_cases e : i=j
  · exact Or.inl e
  by_cases l : p i=.halt
  · exact Or.inr (Or.inl l)
  refine Or.inr (Or.inr (Classical.byContradiction (fun w => v ⟨q,i,j,g,e,by simp [g],?_⟩)))
  intro c r
  by_cases z : c.x=0 <;> simp [stopped,step,r,g,l,w,z]

theorem single (e : few p) (o : ¬closed p) (a : ¬Blind.terminal p)
    (v : ¬Blind.blind p) (u : ¬Blind.blind (swapped p)) : Transfer.single p := by
  intro q i r j d y f z
  by_cases l : q=r
  · exact l
  obtain ⟨x,w,g,c⟩ := inc a
  obtain ⟨t,n,b,t0,_,t1⟩ := split v
  obtain ⟨b',k0,k1,b0,_,b1⟩ := split u
  have b2 : p b'=.decY k0 k1 := by
    cases g : p b' <;> simp [swapped,g] at b0 <;> simp [b0]
  obtain ⟨s0,w0,r0⟩ := exits o
  let qs := [q,r,x,t,b']
  have nodup : qs.Nodup := by
    have h1 : ([r,x,t,b'].map p).Nodup := by simp [g,t0,b2,f]
    have h2 := List.Pairwise.of_map p (fun _ _ a b => a (congrArg p b)) h1
    have h3 : q≠x := fun e => by rw [e,g] at d;contradiction
    have h4 : q≠t := fun e => by rw [e,t0] at d;contradiction
    have h5 : q≠b' := fun e => by rw [e,b2] at d;contradiction
    exact List.nodup_cons.mpr ⟨by simp [l,h3,h4,h5],h2⟩
  have live (k : Label m) (l : k∈qs) : Blind.live p k := by
    have q0 : Blind.live p q := ⟨by simp [d],fun _ h => by simp [stopped,step,h,d,y]⟩
    have r1 : Blind.live p r := ⟨by simp [f],fun _ h => by simp [stopped,step,h,f,z]⟩
    simp only [qs,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl
    · exact q0
    · exact r1
    · exact c
    · exact t1
    exact Blind.from_swap b1
  have skip : s0.pc∉qs := fun h => (live s0.pc h).2 s0 rfl r0
  have a0 : (s0.pc::qs).Nodup := List.nodup_cons.mpr ⟨skip,nodup⟩
  have u0 := e _ a0 (by
    intro i l
    rcases List.mem_cons.mp l with rfl|w
    · exact w0
    exact (live i w).1)
  simp [qs] at u0

theorem closed.reverse (f : closed (swapped p)) : closed p := by
  intro c a v
  apply f (exchange c)
  · cases e : p c.pc <;> simp [stopped,swapped,exchange,e] <;> exact a e
  rw [Route.commutes]
  simp [stopped,exchange,swapped,show p (step p c).pc=.halt from v]

theorem five (e : few p) : simple p := by
  by_cases o : closed p
  · exact Or.inl o
  by_cases a : Blind.terminal p
  · exact Or.inr (Or.inr (Or.inl a))
  by_cases b : Blind.terminal (swapped p)
  · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
  by_cases c : Blind.blind p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))
  by_cases d : Blind.blind (swapped p)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d))))
  exact Or.inr (Or.inl ⟨single e o a c d,
    single e.reverse (fun f => o f.reverse) b d (by rw [Transfer.involution];exact c)⟩)

theorem plan (o : ordered p r) (v : ∀ q, few (restrict p r (r q))) : Plan p r :=
  ⟨o,fun q => five (v q)⟩

end Rule30.Two.Column.Path.Region
