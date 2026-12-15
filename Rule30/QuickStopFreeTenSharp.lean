import Rule30.QuickStopFreeTenToggle

/-! All three postponements are attained after an actual
miss. The three input rows have zero eastern tail. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Ten

variable {x : Row} {n k z : Nat}

private theorem repeatStep (a : Armed x) (h : hit x=false) (g : Upper x (n+11) z) :
    Upper (run x 11) n (advance z) := by
  have go (t : Nat) (l : t≤11) :
      Upper (run x t) (n+(11-t)) (forward z t) := by
    induction t with
    | zero => exact g
    | succ t ih =>
      have u := ih (by omega)
      rw [show n+(11-t)=n+(11-(t+1))+1 by omega] at u
      have v := u.step
      rw [clock a h l] at v
      exact v
  exact go 11 (by decide)

theorem replay (a : Armed x) (g : Upper x (n+11*k) z) (h : ∀ j<k,trial x j=false) :
    Upper (run x (11*k)) n (raw z k) := by
  induction k generalizing n with
  | zero => exact g
  | succ k ih =>
    have b : ∀ j<k,trial x j=false := fun j l => h j (by omega)
    rw [show n+11*(k+1)=n+11+11*k by omega] at g
    rw [Nat.mul_succ,run_add]
    exact repeatStep (a.visit b) (h k (by omega)) (ih g b)

def predicted (z j : Nat) := test (raw z j/64%32)

theorem witness (a : Armed x) (g : Upper x (11+11*k) z)
    (h : ∀ j : Fin (k+1),predicted z j=decide (j.val=k)) : First (trial x) k := by
  have w (j : Nat) (l : j≤k) (v : ∀ i<j,trial x i=false) : trial x j=decide (j=k) := by
    have d := replay (k:=j) (n:=11) (z:=z) a (fun i p => g i (by omega)) v
    rw [trial,hit,gate d (by decide)]
    exact h ⟨j,by omega⟩
  have u : ∀ j<k,trial x j=false := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro l
      rw [w j (by omega) (fun i v => ih i v (by omega)),decide_eq_false (by omega)]
  exact ⟨(w k (Nat.le_refl _) u).trans (decide_eq_true rfl),u⟩

def Example (i j : Nat) :=
  First (issued (row i 0)) 1 ∧ Loss (row i 0) 43 ∧ Break (trace (row i 0) 1) (11*j+21)

private theorem example_of (i : Nat) (u : choose (i%128)=0)
    (v : choose (Port.sample (advance (key i)))=2) (l : 2≤k)
    (w : ∀ j : Fin (k+1),predicted (advance (key i) ^^^ 512) j=decide (j.val=k)) :
    Example i k := by
  have m := member i 0
  have a := m.1
  have p : ∀ j<1,issued (row i 0) j=false := by
    intro j b
    rw [show j=0 by omega]
    change decide (delay (row i 0)≠0)=false
    rw [now m,u];decide
  have y : Primed (run (row i 0) 11) := a.visit p
  have g (n : Nat) : Upper (run (row i 0) 11) n (advance (key i)) := by
    exact a.replay (east _ _)
  have f : First (issued (row i 0)) 1 := by
    refine ⟨?_,p⟩
    change decide (delay (run (row i 0) 11)≠0)=true
    rw [tap (g 26) (by decide),v];decide
  have e : Upper (change (run (row i 0) 11)) (11+11*k) (advance (key i) ^^^ 512) := by
    intro j h
    rw [change,g _ _ h,Nat.testBit_xor,show 512=2^9 by decide,Nat.testBit_two_pow]
    by_cases b : j=9
    · subst j
      rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  refine ⟨f,(postpone a f (by decide)).1,?_⟩
  rw [show 11*k+21=11*1+(11*k+10) by omega]
  exact receipt a p (by omega) (sound y (witness (active y) e w))

set_option maxRecDepth 2000
set_option maxHeartbeats 3000000

theorem sharp : Example 30 4 ∧ Example 9 6 ∧ Example 242 8 := by
  refine ⟨example_of 30 ?_ ?_ ?_ ?_,example_of 9 ?_ ?_ ?_ ?_,example_of 242 ?_ ?_ ?_ ?_⟩ <;>
    decide +kernel

end Rule30.Quick.Stop.Free.Port.Map.Ten
