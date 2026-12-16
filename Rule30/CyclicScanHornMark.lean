import Rule30.CyclicScanHornProgram

/-! Phase four occurs exactly on the empty source branch. Every other packet, including both deferred states, is quiet on the fixed sensor. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

theorem order (p q : Nat) (b : Bool) : early p q≤boundary p q b ∧ boundary p q b≤late p q := by
  have g := dates p q
  cases b <;> simp [boundary] <;> omega

theorem marked (p q : Nat) (a b : Bool) (j : Nat) :
    label p q a b j=4 ↔ a=false ∧ boundary p q b≤j := by
  have d := dates p q
  have o := order p q b
  by_cases t : j<early p q
  · apply iff_of_false _ (by omega)
    rw [label]
    split
    · cases a <;> cases b <;> decide
    split
    · cases a <;> cases b <;> decide
    cases a <;> cases b <;> decide
  rw [label,if_neg (by omega),if_neg (by omega),if_neg t,tail]
  split
  · exact iff_of_false (by cases a <;> decide) (by omega)
  rename_i u
  rw [and_iff_left (show boundary p q b≤j by omega)]
  generalize odd _=s
  cases a <;> cases s <;> decide

theorem quiet (p q k : Nat) (h : k%4≠0) : cost (feed p q k).pre<5 := by
  have g := silent (stage p q (k/4))
  rw [feed]
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · rw [r];exact g.1
  · rw [r];exact g.2.1
  rw [r];exact g.2.2

theorem activeAt (p q : Nat) (a b : Bool) (k : Nat) :
    active (feed p q k) (state (feed p q) 0 (initial a b) k) ↔
      ∃j,k=4*j ∧ a=false ∧ boundary p q b≤j := by
  by_cases l : k%4=0
  · obtain ⟨j,rfl⟩ := (show ∃j,k=4*j from ⟨k/4,by omega⟩)
    rw [probe,programStep,mark,marked]
    constructor
    · exact fun h => ⟨j,rfl,h⟩
    rintro ⟨r,u,h⟩
    rwa [show j=r by omega]
  constructor
  · intro h
    have v := h.1
    have u := quiet p q k l
    omega
  rintro ⟨_,e,_⟩
  omega

def signal (p q : Nat) (a b : Bool) (t : Nat) :=
  ∃j,t=tick j+952 ∧ line p q a b j=[]
def missing (p q : Nat) (a b : Bool) (t : Nat) :=
  ∃j,t=tick j+1438 ∧ line p q a b j=[]

theorem timed (p q : Nat) (a b : Bool) (t : Nat) :
    (∃k,t=anchor k ∧ active (feed p q k) (state (feed p q) 0 (initial a b) k)) ↔
       signal p q a b t := by
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨j,rfl,z⟩ := (activeAt _ _ _ _ _).mp h
    exact ⟨j,by unfold anchor tick period;omega,(ended _ _ _ _ _).mpr z⟩
  rintro ⟨j,rfl,h⟩
  exact ⟨4*j,by unfold anchor tick period;omega,(activeAt _ _ _ _ _).mpr
    ⟨j,rfl,(ended _ _ _ _ _).mp h⟩⟩

end Rule30.CyclicScan.Horn
