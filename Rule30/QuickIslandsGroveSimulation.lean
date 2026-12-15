import Rule30.QuickIslandsGroveInstall

/-! One functional full-row simulation handles the empty tape
and all generation depths and data lengths together. -/
namespace Rule30.Quick.Islands.Grove

def view (D : Layout) (d : Nat) (w : Data) (j : Nat) :=
  run (D.install (coded d w)) (clock D d w j)

theorem immediate (D : Layout) (d : Nat) (w : Data) (j : Nat) :
    watch.fires (view D d w j) ↔ target.marked (source d w j) := by
  rw [view,exact]
  constructor
  · rintro ⟨i,h,e⟩
    rwa [injective _ _ _ _ _ e]
  exact fun h => ⟨j,h,rfl⟩

theorem more (d : Nat) (w : Data) (j : Nat) :
    source d w (j+1)=CTS.next (source d w j) :=
  add _ j 1

def sim (D : Layout) : Simulation (@CTS.next machine) target.marked watch where
  Rel s x := (∃ d w j,s=source d w j ∧ x=view D d w j) ∨
    (s=CTS.initial machine [] ∧ ∃ t,x=run (D.install []) t)
  finish := by
    rintro _ _ (⟨d,w,j,rfl,rfl⟩|⟨rfl,t,rfl⟩) m
    · exact ⟨0,(immediate _ _ _ _).mpr m⟩
    exact False.elim (by have := m.2;contradiction)
  advance := by
    rintro _ _ (⟨d,w,j,rfl,rfl⟩|⟨rfl,t,rfl⟩) m
    · have a := forward D d w j (j+1) (by omega)
      refine ⟨clock D d w (j+1)-clock D d w j,by omega,
        .inl ⟨d,w,j+1,(more _ _ _).symm,?_⟩,?_⟩
      · rw [view,view,←run_add,Nat.add_sub_of_le (by omega)]
      intro t l h
      rw [view,←run_add,exact] at h
      obtain ⟨i,f,e⟩ := h
      rcases Nat.lt_trichotomy i j with u|u|u
      · have := forward D d w i j u;omega
      · exact m (u ▸ f)
      by_cases b : i=j+1
      · rw [b] at e;omega
      have := forward D d w (j+1) i (by omega)
      omega
    refine ⟨1,by decide,.inr ⟨rfl,t+1,(run_add _ _ _).symm⟩,?_⟩
    intro n _ h
    rw [←run_add] at h
    exact D.empty ⟨_,h⟩

theorem initial (D : Layout) (d : Nat) (w : Data) :
    (sim D).Rel (CTS.initial machine (input d w)) ((code D).row (input d w)) := by
  rw [install]
  refine .inl ⟨d,w,0,rfl,?_⟩
  rw [view,zero];rfl

theorem initial_empty (D : Layout) :
    (sim D).Rel (CTS.initial machine []) ((code D).row []) := by
  rw [row_eq]
  exact .inr ⟨rfl,0,rfl⟩

theorem certificate (D : Layout) (d : Nat) (w : Data) :
    watch.eventually ((code D).row (input d w)) ↔
      Halts CTS.next target.marked (CTS.initial machine (input d w)) :=
  ((sim D).correct (initial _ _ _)).symm

private theorem disjoint (D : Layout) (d : Nat) (w : Data) (j t : Nat) :
    view D d w j≠run (D.install []) t := by
  intro h
  have a := (D.distinct _ _ _ _ h).1
  have b := size d w
  rw [a,List.length_nil] at b
  omega

theorem functional (D : Layout) {x : Row} {s r : Cfg}
    (a : (sim D).Rel s x) (b : (sim D).Rel r x) : s=r := by
  rcases a with ⟨d,w,i,rfl,h⟩|⟨rfl,t,h⟩ <;>
    rcases b with ⟨e,v,j,rfl,g⟩|⟨rfl,u,g⟩
  · obtain ⟨q,z⟩ := D.distinct _ _ _ _ (h.symm.trans g)
    obtain ⟨rfl,rfl⟩ := unique q
    rw [injective _ _ _ _ _ z]
  · exact False.elim (disjoint _ _ _ _ _ (h.symm.trans g))
  · exact False.elim (disjoint _ _ _ _ _ (g.symm.trans h))
  rfl

end Rule30.Quick.Islands.Grove
