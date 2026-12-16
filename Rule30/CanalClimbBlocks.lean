import Rule30.CanalClimbBoard

/-! Each request controls its own finite interval. Every interval
has a site where the two alternatives differ. -/
namespace Rule30.CanalClimb.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open QueueVeto.Contact
open CanalClimb.Return

variable {m k : Nat} {d : Int} {l : List Nat}

def slot (m k : Nat) (v : Bool) (j : Int) :=
  if v then input k true j else stock m j

theorem Plan.interval (p : Plan m d l) (h : k∈l) :
    ∃ r : Int, d≤r ∧ r<pin k ∧ Agree k m r ∧
      ∀ v j, r<j → j≤pin k → board m v l j=slot m k (v k) j := by
  induction p with
  | nil => contradiction
  | @cons d i l a e q ih =>
    rcases List.mem_cons.mp h with rfl|h
    · refine ⟨d,by omega,a,e,?_⟩
      intro v j _ b
      simp only [board,if_pos b,slot]
    obtain ⟨r,g,u,b,f⟩ := ih h
    refine ⟨r,by omega,u,b,?_⟩
    intro v j s t
    simp only [board,if_neg (by omega : ¬j≤pin i)]
    exact f v j s t

theorem separate (s : d<pin k) (h : Agree k m d) :
    ∃ j, d<j ∧ j≤pin k ∧ input k true j≠stock m j := by
  apply Classical.byContradiction
  intro ng
  have common (j : Int) (u : j≤pin k) : stock m j=input k true j := by
    by_cases a : j≤d
    · exact (h j a).symm.trans ((raised k).1 j (by omega)).symm
    exact Eq.symm (Classical.byContradiction (fun b => ng ⟨j,by omega,u,b⟩))
  have z : On (stock m) k :=
    ⟨fun j u => (common j (by omega)).trans ((raised k).1 j u),
     (common _ (by omega)).trans (raised k).2⟩
  exact disabled _ _ z.alarm.1.1

theorem Plan.cell (p : Plan m d l) (h : k∈l) :
    ∃ j, d<j ∧ j≤pin k ∧ ∀ v w,
      board m v l j=board m w l j ↔ v k=w k := by
  obtain ⟨r,a,b,g,e⟩ := p.interval h
  obtain ⟨j,s,t,z⟩ := separate b g
  refine ⟨j,by omega,t,?_⟩
  intro v w
  rw [e v j s t,e w j s t]
  cases v k <;> cases w k <;> simp [slot,z,Ne.symm z]

theorem Plan.far (p : Plan m d l) (v : Nat → Bool) (j : Int)
    (h : pin m<j) : board m v l j=false := by
  induction p with
  | nil =>
    rw [board]
    exact clear (u:=0) (by omega) (by unfold pin at h;omega)
  | @cons d i l _ _ q ih =>
    have g := q.last
    simp only [board,if_neg (by omega : ¬j≤pin i),ih]

end Rule30.CanalClimb.Choice
