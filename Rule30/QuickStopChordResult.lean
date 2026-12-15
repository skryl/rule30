import Rule30.QuickStopChordCheck
import Rule30.QuickStopChordRow

/-! Each changed initial row waits for its first genuine local
trigger. Only then does it issue a permanent break at site 3. -/
namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxRecDepth 6000
set_option exponentiation.threshold 16384

variable {b : Bool} {i : Nat} {x : Row} (h : i<total b) (g : On b x)
include h g

theorem issuedAt :
    First (issued (flip b i x)) (waits b i) ∧
    arrival (flip b i x) (waits b i)=date b i := by
  obtain ⟨a,v⟩ := prepared h g
  have t := checked _ _ h
  rw [OK,Bool.and_eq_true,decide_eq_true_eq] at t
  constructor
  · apply a.positive v (by decide) t.1
    rw [t.2,gap]
    omega
  rw [arrival,choice,delay,a.prefix v (by decide) t.1 (Nat.le_refl _),t.2]
  rfl

theorem changes :
    (∀t<date b i,run (flip b i x) t 3=idle t) ∧
    (∀t,reports (flip b i x) t ↔ t=date b i) ∧
    (∀t,date b i≤t → ∃d,d<34 ∧
      run (flip b i x) (t+d) 3≠run (flip b i x) (t+d+11) 3) := by
  obtain ⟨e,f⟩ := issuedAt h g
  rw [←f]
  exact (prepared h g).1.break_at e

theorem firstChange :
    (∀t<date b i,run (flip b i x) t 3=run x t 3) ∧
    run x (date b i) 3=false ∧ run (flip b i x) (date b i) 3=true := by
  have c := changes h g
  refine ⟨fun t l => (c.1 t l).trans (always g t).symm,?_,?_⟩
  · rw [always g,idle,date,show (11*number b i+10)%11=10 by omega]
    decide
  exact ((c.2.1 _).mpr rfl).2.2.2.2.2

theorem distinguish {j : Nat} (r : i<j) (v : j<total b) :
    ∃t,run (flip b i x) t 3≠run (flip b j x) t 3 := by
  obtain ⟨_,e,y⟩ := firstChange h g
  have z := (firstChange v g).1 _ (sorted r v)
  exact ⟨_,by rw [z,e,y];decide⟩

omit h g in
theorem range : date false 0=32 ∧ date false 62=10350 ∧
    date true 0=32 ∧ date true 66=11098 := by
  decide +kernel

end Rule30.Quick.Stop.Free.Port.Chord
