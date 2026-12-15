import Rule30.TwoColumnBlindLive

/-! At most five labels give a uniform effective cutoff. -/
namespace Rule30.Two.Column.Path.Blind
open Reach
open Ray (Table State Label)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b : Nat}

theorem four_live (a : First.atStep p s h) (v : covers s b) (u : deadline m b≤h) :
    ∃ qs : List (Label m), qs.length=4 ∧ qs.Nodup ∧ ∀ q∈qs, live p q := by
  have c : covers (exchange s) b := ⟨v.2,v.1⟩
  obtain ⟨i,_,e,t⟩ := liveY a v u
  obtain ⟨j,_,_,f,_,w⟩ := liveX a v u
  obtain ⟨k,x,g,y⟩ := liveY (Height.mirror a) c u
  obtain ⟨l,z,r,d,_,q⟩ := liveX (Height.mirror a) c u
  have g0 : p k=.incX x := by
    cases z : p k <;> simp [swapped,z] at g <;> simp [g]
  have d0 : p l=.decY z r := by
    cases u : p l <;> simp [swapped,u] at d <;> simp [d]
  have no : ([i,j,k,l].map p).Nodup := by simp [e,f,g0,d0]
  refine ⟨[i,j,k,l],rfl,List.Pairwise.of_map p (fun _ _ a b => a (congrArg p b)) no,?_⟩
  simp [t,w,from_swap y,from_swap q]

theorem many (a : First.atStep p s h) (v : covers s b) (u : deadline m b≤h) :
    6≤m+1 := by
  cases h with
  | zero =>
    have l : 0<(m+1)*(rangeX m b+(m+1)+1) := Nat.mul_pos (by omega) (by omega)
    unfold deadline stages at u
    omega
  | succ h =>
    obtain ⟨qs,t,w,f⟩ := four_live a v u
    let c := stateAt p s h
    let q := (step p c).pc
    have e : p q=.halt := by
      have e0 : stopped p (stateAt p s (h+1)) := a.1
      rw [Height.last] at e0
      exact e0
    have g : p c.pc≠.halt := a.2 h (by omega)
    have n : (q::c.pc::qs).Nodup := by
      have k : q≠c.pc := fun u => g (u ▸ e)
      have d : q∉qs := fun l => (f q l).1 e
      have r : c.pc∉qs := fun l => (f c.pc l).2 c rfl e
      simp [w,d,r,k]
    have l := Pool.length_le (t:=Paths.labels m) n (fun _ _ => Pool.label_mem _)
    simpa [t,Paths.labels] using l

theorem cutoff (q : Label m) (b : Nat) (g : m+1≤5) : complete q b (deadline m b) := by
  intro p s _ v h a
  apply Nat.lt_of_not_ge
  intro e
  have := many a v e
  omega

def cap (b : Nat) := 5*(6*b+25)*(b+5)+5*(6*b+31)

theorem calculated (b : Nat) : deadline 4 b=cap b := by
  unfold deadline stages budget Height.stages cap rangeX rangeY
  rw [show b+(4+1)*(b+(4+1))=6*b+25 by omega,show 6*b+25+(4+1)+1=6*b+31 by omega]
  apply Nat.max_eq_right
  change 5*(12*b)≤5*(6*b+25)*(b+5)+5*(6*b+31)
  have e := Nat.mul_le_mul_left (5*(6*b+25)) (show 2≤b+5 by omega)
  omega

theorem five (q : Label 4) (b : Nat) : complete q b (cap b) := by
  rw [← calculated]
  exact cutoff q b (by decide)

end Rule30.Two.Column.Path.Blind
