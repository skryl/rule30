import Rule30.CouplerStripeSwitchResult

/-! One initial cell selects between two physical seven-tick
disagreements at arbitrarily large separation. It also changes
which answer appears at the fixed station. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def slow (n : Nat) := entries (fun _ => false) (pin n)

theorem single (n : Nat) :
    slow n 0=true ∧ compare 0 n 0=false ∧
    ∀i : Int,i≠0 → slow n i=compare 0 n i := by
  refine ⟨by simp [slow,entries],by exact (inputs 0 n).1,?_⟩
  intro i l
  unfold slow compare entries pin
  by_cases a : i<0
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  by_cases e : i%980=0
  · rw [if_pos e,if_pos e,decide_eq_false (by omega)]
  rw [if_neg e,if_neg e]

theorem delayed (n : Nat) :
    (∀t,1900≤t → Break (slow n) (offset n+237) t) ∧
    Signalled (slow n) (980*n+2081) false ∧
    Rule30.run (slow n) (980*n+2081+1) (-1902)=false := by
  have a : Empty (fun _ => false) (pin n) n := by
    intro i l
    exact ⟨rfl,decide_eq_false (by omega)⟩
  have b : Occupied (fun _ => false) (pin n) n := Or.inr (decide_eq_true rfl)
  have e : arrival (fun _ => false) n=980*n+2081 := by
    rw [arrival,launchAt,show index false=179 by decide]
    omega
  have y := And.intro (detect a b) (writes a b)
  rw [e] at y
  exact ⟨fun t l => earliest a b l,y⟩

theorem immediate (n : Nat) :
    (∀t,1900≤t → Break (compare 0 n) 57 t) ∧
    Signalled (compare 0 n) 1953 true ∧
    Rule30.run (compare 0 n) (1953+1) (-1902)=true := by
  have a : Empty (pin 0) (pin n) 0 := by intro i l;omega
  have b : Occupied (pin 0) (pin n) 0 := Or.inl (decide_eq_true rfl)
  have y := compareAt 0 n
  have f : arrivalTime 0 n=1953 := by simp [arrivalTime]
  rw [f,decide_eq_true (Nat.zero_le n)] at y
  exact ⟨fun t l => earliest a b l,y⟩

end Rule30.WriteChain.Switch
