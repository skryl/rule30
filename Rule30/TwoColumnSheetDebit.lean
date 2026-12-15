import Rule30.TwoColumnSheetGate

/-! All delayed replies on a positive arrival require the free
instruction to consume X, and to halt on its zero exit. -/
namespace Rule30.Two.Column.Path.Six.Gate
open Reach
open First (atStep)
open Ray (Table State Label)
variable {p : Table 5} {x y n h : Nat} {s : State 5}


theorem empty (v : Fixed p) {q z : Label 5} (g : p 4=.decY q z) (n i : Nat)
    (u : (stateAt p ⟨4,n,0⟩ i).pc=4) : (stateAt p ⟨4,n,0⟩ i).y=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Height.last] at u ⊢
    generalize stateAt p ⟨4,n,0⟩ i=t at *
    rcases cases6 t.pc with e|e|e|e|e|e
    · simp [step,e,v.a] at u
    · by_cases y : t.y=0 <;> simp [step,e,v.b,y] at u ⊢
    · simp [step,e,v.c] at u
    · by_cases x : t.x=0 <;> simp [step,e,v.d,x] at u
    · simp [step,e,g,ih e]
    simp [step,e,v.halt] at u

theorem late (v : Fixed p) (u : atStep p ⟨4,n+1,0⟩ h) (l : 1<h) :
    ∃ q, p 4=.decX q 5 ∧ q≠5 := by
  have k : (step p ⟨4,n+1,0⟩).pc≠5 := by
    intro e
    apply u.2 1 l
    change p (step p ⟨4,n+1,0⟩).pc=.halt
    rw [e,v.halt]
  have d : p 4≠.halt := u.2 _ (by omega : 0<h)
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨t,rfl,w,f⟩ := finish v d u
    cases g : p 4 with
    | halt => contradiction
    | incX q | incY q =>
      simp [step,w,g] at k f
      contradiction
    | decY q z =>
      have b := empty v g (n+1) h w
      simp [step,w,g,b] at k f
      contradiction
    | decX q z =>
      have k0 : q≠5 := by simpa [step,g] using k
      by_cases b : (stateAt p ⟨4,n+1,0⟩ h).x=0
      · simp [step,w,g,b] at f
        exact ⟨q,by rw [f],k0⟩
      simp [step,w,g,b,k0] at f

theorem same (u : atStep p s h) (v : atStep p s n) : h=n := by
  rcases Nat.lt_trichotomy h n with l|l|l
  · exact False.elim (v.2 _ l u.1)
  · exact l
  exact False.elim (u.2 _ l v.1)

theorem reduce (v : Fixed p) (u : atStep p ⟨4,n+1,0⟩ h) (l : 1<h) :
    ∃ q k, p 4=.decX q 5 ∧ k<h ∧ h≤k+4*n+3 ∧ atStep p ⟨4,n,0⟩ k := by
  obtain ⟨q,g,f⟩ := late v u l
  obtain ⟨j,t,w⟩ := entered u (by simp [stopped,g])
  simp only [step,g,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at w
  rcases cases6 q with e|e|e|e|e|e <;> subst q
  · obtain ⟨i,x,b⟩ := entered w (by simp [stopped,v.a])
    simp only [step,v.a] at b
    obtain ⟨k,y,a⟩ := paid v b
    have := same u a
    omega
  · obtain ⟨k,z,a⟩ := paid v w
    exact ⟨1,k,g,by omega,by omega,a⟩
  · obtain ⟨i,x,b⟩ := entered w (by simp [stopped,v.c])
    simp only [step,v.c] at b
    obtain ⟨k,y,a⟩ := spent v b
    have := same u a
    omega
  · obtain ⟨k,z,a⟩ := spent v w
    exact ⟨3,k,g,by omega,by omega,a⟩
  · exact ⟨4,j,g,by omega,by omega,w⟩
  contradiction

end Rule30.Two.Column.Path.Six.Gate
