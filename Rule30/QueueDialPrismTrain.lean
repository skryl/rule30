import Rule30.QueueDialPrismStretch

/-! Advancing the front pulse train takes two overlapping reflections.
Only bounded counts 8 and 10 select a pop. During appends, the writer
itself selects the pulse at which control resumes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

def train (s u : Nat) : Nat → Nat → Nat → Prop
  | 0,t,v => t=s ∧ v=u
  | k+1,t,v => ∃a,mirror s u a ∧ train u a k t v

/-- The endpoint stops the current train on the last selected pulse.
It need not launch a reflection for a pulse past that one. -/
def count (s u : Nat) : Nat → Nat → Prop
  | 0,t => t=s
  | 1,t => t=u
  | k+2,t => ∃a,mirror s u a ∧ count u a (k+1) t

/-- The new trigger has arrived. The writer has supplied t. -/
def sync (s u t v : Nat) := ∃k,train s u k t v

theorem regular (s h k t v : Nat) :
    train s (s+h) k t v ↔ t=s+h*k ∧ v=t+h := by
  induction k generalizing s with
  | zero => simp [train];omega
  | succ k ih =>
    rw [train,Nat.mul_succ]
    have y : ∀a,mirror s (s+h) a ↔ a=s+h+h := by
      intro a
      rw [returned _ _ _ (by omega)];omega
    constructor
    · rintro ⟨a,g,z⟩
      rw [(y a).mp g,ih] at z;omega
    exact fun g => ⟨_,(y _).mpr rfl,(ih _).mpr (by omega)⟩

theorem selected (s h k t : Nat) : count s (s+h) k t ↔ t=s+h*k := by
  induction k generalizing s with
  | zero => simp [count]
  | succ k ih =>
    cases k with
    | zero => simp [count]
    | succ k =>
      rw [count,Nat.mul_succ h (k+1)]
      have y : ∀a,mirror s (s+h) a ↔ a=s+h+h := by
        intro a
        rw [returned _ _ _ (by omega)];omega
      constructor
      · rintro ⟨a,g,z⟩
        rw [(y a).mp g,ih] at z;omega
      exact fun g => ⟨_,(y _).mpr rfl,(ih _).mpr (by omega)⟩

theorem resumed (s h t v : Nat) (l : ∃k,t=s+h*k) :
    sync s (s+h) t v ↔ v=t+h := by
  constructor
  · rintro ⟨k,g⟩
    exact ((regular ..).mp g).2
  intro g
  obtain ⟨k,e⟩ := l
  exact ⟨k,(regular ..).mpr ⟨e,g⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
