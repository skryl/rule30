import Rule30.Quad.GliderGuardSwitch

/-! Arbitrarily delayed changes to the outcome of the same fixed
detector. A single physical edit at tick 16416 exchanges a permanently
silent orbit and one with its first alarm at the last decrement. -/
namespace Rule30.Quad.Glider.Guard

theorem late (b : Bool) (n i : Nat) :
    request (program b (word n (n+1))) i ↔ b=true ∧ i=2*n+2 := by
  by_cases a : i<2
  · exact iff_of_false (prefixQuiet b _ i a).2 (by omega)
  obtain ⟨k,rfl⟩ : ∃ k,i=k+2 := ⟨i-2,by omega⟩
  rw [request,tailBalance,tailOp,account,instruction]
  cases b <;> split <;> (try split) <;> simp [reserve,Op.check] <;> omega

theorem high {read : Nat → Bool} {b : Bool} {n : Nat}
    (f : Faithful (program b (word n (n+1))) read) :
    (∀ i<2*n+2,read i=false) ∧ read (2*n+2)=b ∧
    ((∃ i,read i=true) ↔ b=true) := by
  have g : ∀ i<2*n+2,¬request (program b (word n (n+1))) i :=
    fun i a => by rw [late];omega
  refine ⟨(f.clear _).mpr g,?_,?_⟩
  · rw [Bool.eq_iff_iff,f _ (safe _ _ g),late]
    simp
  rw [f.detects]
  constructor
  · rintro ⟨i,h⟩
    exact ((late b n i).mp h).1
  exact fun e => ⟨2*n+2,(late b n _).mpr ⟨e,rfl⟩⟩

theorem ordinary (b : Bool) (n : Nat) :
    let x := seed (program b (word n (n+1)))
    (∀ i<2*n+2,pulse x i=false) ∧ pulse x (2*n+2)=b ∧ (alarm x ↔ b=true) :=
  high (sample_iff _)

theorem reversed (b : Bool) (n : Nat) :
    let read := experiment b (word n (n+1))
    (∀ i<2*n+2,read i=false) ∧ read (2*n+2)=(!b) ∧
    ((∃ i,read i=true) ↔ b=false) := by
  simpa only [Bool.not_eq_true'] using high (simulates b (word n (n+1)))

end Rule30.Quad.Glider.Guard
