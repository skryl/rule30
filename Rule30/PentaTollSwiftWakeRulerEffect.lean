import Rule30.PentaTollSwiftWakeRulerInput

/-!
For any two inputs differing in a single A literal, this is the
exact difference set of their complete report sequences. With B low
they agree at every date. With B high they disagree at all and only
the visits of that packet. The two rows in that case have the sole
generated sum difference proved in the preceding file.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {w : List Inputs} {i : Nat} {p : Inputs}

theorem unique {k r m n : Nat} (h : date k m=date r n) : k=r := by
  have a := congrArg path h
  rw [location,location,h] at a
  omega

theorem effectAt (h : w[i]?=some p) (k m : Nat) :
    (¬(signal w (date k m) ↔ signal (w.set i p.toggle) (date k m))) ↔
    p.b=true ∧ k=depth i := by
  by_cases j : k=depth i
  · subst k
    rw [reading h,reading (List.getElem?_set_self (existsAt h)),Inputs.out,Inputs.out,
      Inputs.toggle]
    dsimp only
    cases p.a <;> cases p.b <;> cases p.c <;> simp
  rw [exactSlot,exactSlot]
  have a : (∃ n,k=depth n ∧ high w n) ↔ ∃ n,k=depth n ∧ high (w.set i p.toggle) n := by
    constructor
    · rintro ⟨n,e,q,b,v⟩
      exact ⟨n,e,q,by rw [List.getElem?_set_ne (by rintro rfl;contradiction),b],v⟩
    rintro ⟨n,e,q,b,v⟩
    rw [List.getElem?_set_ne (by rintro rfl;contradiction)] at b
    exact ⟨n,e,q,b,v⟩
  exact ⟨fun l => False.elim (l a),fun l => False.elim (j l.2)⟩

theorem effect (h : w[i]?=some p) (t : Nat) :
    (¬(signal w t ↔ signal (w.set i p.toggle) t)) ↔
    p.b=true ∧ ∃ m,t=date (depth i) m := by
  constructor
  · intro e
    have g : 2<t := by
      apply Nat.lt_of_not_le
      intro a
      exact e ⟨fun s => False.elim (early (clear w) a s),
        fun s => False.elim (early (clear _) a s)⟩
    obtain ⟨k,m,rfl⟩ := covered g
    obtain ⟨f,u⟩ := (effectAt h k m).mp e
    exact ⟨f,m,by rw [u]⟩
  rintro ⟨f,m,rfl⟩
  exact (effectAt h _ _).mpr ⟨f,rfl⟩

theorem generatedEffect (h : w[i]?=some p) (on : p.b=true) (u : Nat) :
    let x := seed (data w)
    let z := Stream.flip (run x 1) (origin i+1)
    (¬(view (run z u) (path (1+u)) ↔ signal w (1+u))) ↔
    ∃ m,1+u=date (depth i) m := by
  dsimp only
  rw [causal h on]
  change (¬(signal (w.set i p.toggle) (1+u) ↔ signal w (1+u))) ↔ _
  rw [iff_comm (a := signal (w.set i p.toggle) (1+u)),effect h,on]
  simp

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
