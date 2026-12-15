import Rule30.WatchHeadCanalAnthemTerminal

/-! The 64 schedules also cover every choice to leave later cells
alone. Only the specified cells may differ from the ordinary next
row. A genuine change at even one of them precludes every break. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem

def allowed (n t : Nat) (i : Int) :=
  (t=18 ∧ i=site n+65) ∨ (t=118 ∧ (i=site n+164 ∨ i=site n+158)) ∨
  (t=254 ∧ (i=site n+294 ∨ i=site n+292))

structure Test (n : Nat) (y : Nat → Row) : Prop where
  initial : ∃a,y 0=board n a
  step : ∀t i,¬allowed n (t+1) i → y (t+1) i=Rule30.step (y t) i

variable (n : Nat) (u : Choices)

private theorem ordinaryStep (x : Row) (t s : Nat) (h : s≤t) :
    run x (t+1-s)=Rule30.step (run x (t-s)) := by
  rw [show t+1-s=t-s+1 by omega,run]

theorem test : Test n (path n u) := by
  refine ⟨⟨u.input,rfl⟩,?_⟩
  intro t i h
  unfold allowed at h
  by_cases a : t+1<18
  · rw [path,if_pos a,path,if_pos (by omega),run]
  by_cases b : t+1=18
  · rw [b,path,if_neg (by decide),if_pos (by decide),Nat.sub_self,run,
      headRow,trial,if_neg (by omega),path,if_pos (by omega),show t=17 by omega]
    rfl
  by_cases c : t+1<118
  · rw [path,if_neg a,if_pos c,path,if_neg (by omega),if_pos (by omega),ordinaryStep _ _ _ (by omega)]
  by_cases d : t+1=118
  · rw [d,path,if_neg (by decide),if_neg (by decide),if_pos (by decide),Nat.sub_self,run,
      pairRow,trial,if_neg (by omega),trial,if_neg (by omega),
      path,if_neg (by omega),if_pos (by omega),show t-18=99 by omega]
    rfl
  by_cases e : t+1<254
  · rw [path,if_neg a,if_neg c,if_pos e,path,if_neg (by omega),if_neg (by omega),
      if_pos (by omega),ordinaryStep _ _ _ (by omega)]
  by_cases f : t+1=254
  · rw [f,path,if_neg (by decide),if_neg (by decide),if_neg (by decide),Nat.sub_self,run,
      lastRow,trial,if_neg (by omega),trial,if_neg (by omega),path,if_neg (by omega),
      if_neg (by omega),if_pos (by omega),show t-118=135 by omega]
    rfl
  rw [evolves _ _ _ (by omega)]

namespace Test
variable {n : Nat} {y : Nat → Row} (h : Test n y)
include h

theorem complete : path n (readings n y)=y := by
  funext t
  induction t with
  | zero =>
    obtain ⟨a,e⟩ := h.initial
    change board n (y 0 (site n+49))=y 0
    rw [e]
    cases a
    · rw [(inputBit n).2.1]
    rw [(inputBit n).1]
  | succ t ih =>
    funext i
    by_cases p : allowed n (t+1) i
    · have z := assigned n (readings n y)
      rcases p with ⟨a,rfl⟩|⟨a,rfl|rfl⟩|⟨a,rfl|rfl⟩ <;> rw [a]
      · exact congrArg Choices.head z
      · exact congrArg Choices.left z
      · exact congrArg Choices.right z
      · exact congrArg Choices.kept z
      exact congrArg Choices.added z
    rw [(test n _).step _ _ p,h.step _ _ p,ih]

theorem unique : readings n y=allHigh ↔ y=run (board n true) := by
  constructor
  · intro e
    have f := h.complete
    rwa [e,genuine,eq_comm] at f
  intro e
  rw [e,unedited];rfl

theorem veto (e : y≠run (board n true)) : Prime.Wire.regular n y := by
  have q := safe n (readings n y) (fun l => e (h.unique.mp l))
  rwa [h.complete] at q

theorem changed (t : Nat) (i : Int) (a : y (t+1) i≠Rule30.step (y t) i) :
    Prime.Wire.regular n y := by
  apply h.veto
  intro e
  rw [e,run] at a
  exact a rfl

end Test
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
