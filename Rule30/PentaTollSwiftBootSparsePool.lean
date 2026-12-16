import Rule30.PentaTollSwiftBootSparseCone

/-! If every smaller budget has already failed by a finite horizon,
the search for all future candidates stays in a fixed finite list.
No positions outside the failed tests' cone can survive clipping. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def pool (r : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | b+1 => []::(List.range r).flatMap (fun i=>(pool r b).map (fun s=>i::s))

theorem member (r b : Nat) (s : List Nat) :
    s∈pool r b ↔ s.length≤b ∧ ∀i,i∈s → i<r := by
  induction b generalizing s with
  | zero => cases s <;> simp [pool]
  | succ b ih =>
    cases s with
    | nil => simp [pool]
    | cons i s =>
      simp only [pool,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,
        List.mem_range,List.mem_map,List.cons.injEq,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨j,u,y,v,rfl,rfl⟩
        obtain ⟨k,t⟩ := (ih _).mp v
        refine ⟨k,fun z g=>?_⟩
        rcases g with rfl|w
        · exact u
        exact t _ w
      rintro ⟨k,t⟩
      exact ⟨i,t _ (.inl rfl),s,(ih _).mpr ⟨k,fun j u=>t j (.inr u)⟩,rfl,rfl⟩

variable {P : Test} {r : Nat → Nat} {b k : Nat}

def Lower (P : Test) (r : Nat → Nat) (b k : Nat) :=
  ∀j,j<b → ¬Finite P r j k

theorem Scope.lock (q : Scope P r) (h : Lower P r b k)
    (s : List Nat) (l : s.length≤b) (t : P s k) :
    s.length=b ∧ s∈pool (r k) b := by
  let f := fun i=>decide (i<r k)
  have a : (s.filter f).length≤s.length := List.length_filter_le _ _
  have e : ¬(s.filter f).length<b := by
    intro d
    apply h _ d
    refine ⟨_,Nat.le_refl _,?_,q.trim s k t⟩
    intro i u
    simpa [f] using (List.mem_filter.mp u).2
  have g := (List.length_filter_eq_length_iff (p:=f) (l:=s)).mp (by omega)
  exact ⟨by omega,(member _ _ _).mpr ⟨l,fun i u=>by simpa [f] using g i u⟩⟩

theorem Scope.reject (q : Scope P r) (d : Down P) {n : Nat}
    (l : k≤n) (a : ¬Finite P r b k) : ¬Finite P r b n := by
  rintro ⟨s,u,_,t⟩
  apply a
  refine ⟨_,Nat.le_trans (List.length_filter_le _ _) u,?_,q.trim s k (d s k n l t)⟩
  intro i g
  simpa using (List.mem_filter.mp g).2

theorem Scope.minimum (q : Scope P r) (d : Down P) (b : Nat)
    (small : ∀j,j<b → ¬(∀n,Finite P r j n)) : ∃k,Lower P r b k := by
  induction b with
  | zero => exact ⟨0,fun _ l=>by omega⟩
  | succ b ih =>
    obtain ⟨j,u⟩ := ih (fun i l=>small i (by omega))
    obtain ⟨k,v⟩ := Classical.not_forall.mp (small b (by omega))
    refine ⟨max j k,fun i l=>?_⟩
    by_cases g : i=b
    · subst i;exact q.reject d (by omega) v
    exact q.reject d (by omega) (u _ (by omega))

theorem stable (d : Down P) (xs : List (List Nat)) :
    ∃n,∀s,s∈xs → P s n → ∀j,P s j := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons s xs ih =>
    obtain ⟨m,g⟩ := ih
    by_cases e : ∀j,P s j
    · refine ⟨m,?_⟩
      intro t u h
      rcases List.mem_cons.mp u with rfl|l
      · exact e
      exact g t l h
    obtain ⟨k,z⟩ := Classical.not_forall.mp e
    refine ⟨max m k,?_⟩
    intro t u h
    rcases List.mem_cons.mp u with rfl|l
    · exact False.elim (z (d _ k _ (by omega) h))
    exact g t l (d _ m _ (by omega) h)

theorem Scope.survivor (q : Scope P r) (d : Down P) (h : Lower P r b k)
    (a : ∀n,Finite P r b n) :
    ∃s,s∈pool (r k) b ∧ ∀n,P s n := by
  obtain ⟨s,l,t⟩ := (q.one d b).mp a
  exact ⟨s,(q.lock h _ l (t k)).2,t⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
