import Rule30.QuickStopFreePerchRoute

/-! Four copies of operand 42 at spacing 22, starting after a
miss, certify that the oscillator has reached the all-time waiting
set. All intermediate trials up to the observations must miss. -/
namespace Rule30.Quick.Stop.Free.Port.Perch
open Fresh

variable {x : Row} {j t w k : Nat}

def lane (j : Nat) (x : Row) := 2^15*idx j (operand x)+window x 28 15

private theorem node_bit (a : Fits j (operand x))
    (h : Fits (slot (j+1)) (operand (step x))) (g : x 20=(0x66f:Nat).testBit (j%11))
    (e : w.testBit (lane (slot (j+1)) (step x))=true) :
    (packed 15 (node j w) (deck j).count).testBit (lane j x)=true := by
  apply packed_bit a.2.1
  have s : (get 15 w ((deck (slot (j+1))).slot (operand (step x)))).testBit
      (window (step x) 28 15)=true := by
    rw [h.1];exact get_bit (window_lt _ _ _) e
  have u := pre_row s
  rw [out_row g (by decide : 0<15)] at u
  unfold node
  rw [a.2.2,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and]
  rcases Nat.mod_two_eq_zero_or_one (window x 28 15) with d|d <;> rw [d] at u
  · have v := even_bit (window_lt x 28 15) (by decide : 0<15)
      (Nat.mod_two_eq_zero_iff_testBit_zero.mp d)
    exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨u,v⟩))
  have v := odd_bit (window_lt x 28 15) (by decide : 0<15)
    (Nat.mod_two_eq_one_iff_testBit_zero.mp d)
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨u,v⟩))

set_option maxRecDepth 5000

theorem Track.neutral (a : Track x) : Neutral (run x 77) := by
  apply Classical.byContradiction
  intro h
  have v (r t : Nat) (m : t+r=77) :
      (walk r).testBit (lane (slot t) (run x t))=true := by
    induction r generalizing t with
    | zero =>
      have c : operand (run x 77)=42 := a.2.2 3 (by decide)
      rw [show t=77 by omega,lane,c,show idx (slot 77) 42=0 by decide,Nat.mul_zero,Nat.zero_add]
      rw [walk]
      exact terminal (x:=run x 77) (a.1.visit (k:=7) a.2.1) c h
    | succ r ih =>
      have y := a.route (t:=t+1) (by omega)
      have u := ih (t+1) (by omega)
      rw [run,←next] at y u
      rw [walk,show 77-(r+1)=t by omega]
      exact node_bit (a.route (by omega)) y (a.drive (by omega)) u
  have q := v 77 0 rfl
  rw [empty,Nat.zero_testBit] at q
  contradiction

theorem capture (a : Primed x) (p : ∀ i<k+7,issued x i=false)
    (r : ∀ j<4,operand (run x (11*(k+1+2*j)))=42) :
    Neutral (run x (11*(k+7))) := by
  have v : Track (run x (11*k)) := by
    refine ⟨a.visit (fun j l => p j (by omega)),?_,?_⟩
    · intro j l
      rw [issued,choice,←run_add,←Nat.mul_add]
      exact p _ (by omega)
    intro j l
    rw [←run_add,show 11*k+(11+22*j)=11*(k+1+2*j) by omega]
    exact r _ l
  rw [Nat.mul_add,run_add]
  exact v.neutral

theorem quiet (a : Primed x) (p : ∀ i<k+7,issued x i=false)
    (r : ∀ j<4,operand (run x (11*(k+1+2*j)))=42) :
    (∀ t,run x t 3=idle t) ∧ ∀ i,issued x i=false := by
  have h := (capture a p r).running.2
  have q (i : Nat) : issued x i=false := by
    by_cases s : i<k+7
    · exact p i s
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt s)
    rw [issued,choice,Nat.mul_add,run_add]
    exact h j
  exact ⟨fun t => a.running (k:=t+1) (fun i _ => q i) (by omega),q⟩

end Rule30.Quick.Stop.Free.Port.Perch
