import Rule30.DoubleRelayBobbinUniversalExecute

/-! A fixed finite two-counter interpreter. The entry label and second
counter are constant, and the first counter carries the entire instance.
The interpreter returns to that same format at every nonhalting step. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two
set_option Elab.async false

theorem size_eq : size = 719 := by decide +kernel

theorem entry_eq : entry.val = 3 := by decide +kernel

theorem compiled {a b : World} (h : Leap a b) :
    ∃ k, 0<k ∧ iterateSource (Two.step program)
      (Quotient.initial alphabet interpreter a) k = Quotient.initial alphabet interpreter b := by
  obtain ⟨n,l,e⟩ := h
  refine ⟨Quotient.clock interpreter a n,
    Nat.lt_of_lt_of_le l (Quotient.lower interpreter a n),?_⟩
  rw [program,Quotient.compiled,e]

theorem status (a : World) :
    Two.stopped program (Quotient.initial alphabet interpreter a) ↔
      Quotient.done interpreter a :=
  (Quotient.boundary alphabet interpreter a 0).2.2

variable {m : Nat} (p : Fin m → Instr (Fin m)) (s : Config (Fin m))

def initial : Config (Fin size) := ⟨entry,number p s,0⟩

theorem active : ¬Two.stopped program (initial p s) := by
  intro h
  have u := (status (.copy,number p s)).mp h
  exact Option.noConfusion u

theorem transition (h : ¬ Two.stopped p s) :
    ∃ k, 0<k ∧ iterateSource (Two.step program) (initial p s) k =
      initial p (Two.step p s) :=
  compiled (instruction p s h)

theorem terminal (h : Two.stopped p s) :
    Halts (Two.step program) (Two.stopped program) (initial p s) := by
  obtain ⟨n,e⟩ := stopping p s h
  obtain ⟨k,_,g⟩ := compiled e
  rw [loaded] at g
  exact ⟨k, by rw [initial,g,status]; rfl⟩

theorem fixed :
    Halts (Two.step program) (Two.stopped program) ⟨entry,number p s,0⟩ ↔
      Halts (Two.step p) (Two.stopped p) s := by
  change Halts (Two.step program) (Two.stopped program) (initial p s) ↔ _
  constructor
  · rintro ⟨n,e⟩
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      by_cases h : Two.stopped p s
      · exact ⟨0,h⟩
      obtain ⟨k,l,a⟩ := transition p s h
      have d : k ≤ n := by
        by_cases r : k ≤ n
        · exact r
        rw [show k=n+(k-n) by omega,Quotient.compose,Two.fixed e] at a
        exact False.elim (active p (Two.step p s) (a ▸ e))
      rw [←Nat.add_sub_of_le d,Quotient.compose,a] at e
      obtain ⟨j,g⟩ := ih (n-k) (by omega) (Two.step p s) e
      exact ⟨j+1,g⟩
  rintro ⟨n,e⟩
  induction n generalizing s with
  | zero => exact terminal p s e
  | succ n ih =>
    by_cases h : Two.stopped p s
    · exact terminal p s h
    obtain ⟨k,_,a⟩ := transition p s h
    obtain ⟨j,g⟩ := ih (Two.step p s) e
    exact ⟨k+j,by rw [Quotient.compose,a];exact g⟩

end Rule30.DoubleRelay.Bobbin.Universal
