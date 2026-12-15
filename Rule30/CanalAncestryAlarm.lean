import Rule30.CanalAncestryDepth
import Rule30.QueueVetoAlarm

/-! A station that starts with sixteen quiet ticks needs no prior
knowledge of the arrival phase, the sender or the eastern word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
open QueueVeto.Contact
variable {x : Row} {b : Int} {p t : Nat}

theorem direct (l : Lower x b p) (f : First x b t) (k : 16≤t) :
    Onset (three x b) (t+1) ∧ Onset (two x b) (t+14) := by
  have d := alarms l f (synchronizes l f k).1
  rw [show max 2 (t+1)=t+1 by omega] at d
  exact d.symm

private theorem earliest {u : Nat} (d : hit (run x u) b) : ∃ i, First x b i := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases l : ∃ i<u, hit (run x i) b
    · obtain ⟨i,j,g⟩ := l
      exact ih i j g
    exact ⟨u,d,fun i j g => l ⟨i,j,g⟩⟩

private theorem single {g : Nat → Prop} {r s : Nat} (a : Onset g r) (d : Onset g s) :
    r=s := by
  rcases Nat.lt_trichotomy r s with k|k|k
  · exact False.elim (d.2 r k a.1)
  · exact k
  exact False.elim (a.2 s k d.1)

theorem alarmTimes (l : Lower x b p) (s : Quiet x b 16) (u : Nat) :
    (Onset (three x b) u ↔ ∃ t, First x b t ∧ u=t+1) ∧
    (Onset (two x b) u ↔ ∃ t, First x b t ∧ u=t+14) := by
  have delay (t : Nat) (f : First x b t) : 16≤t :=
    Nat.le_of_not_lt fun h => s t h f.1
  by_cases h : ∃ t, hit (run x t) b
  · obtain ⟨t,k⟩ := h
    obtain ⟨j,f⟩ := earliest k
    obtain ⟨a,d⟩ := direct l f (delay j f)
    refine ⟨⟨fun g => ⟨j,f,single g a⟩,?_⟩,⟨fun g => ⟨j,f,single g d⟩,?_⟩⟩
    · rintro ⟨i,e,rfl⟩
      exact (direct l e (delay i e)).1
    rintro ⟨i,e,rfl⟩
    exact (direct l e (delay i e)).2
  have q := quiet l (fun i e => h ⟨i,e⟩) u
  exact ⟨⟨fun a => False.elim (q.2 a.1),fun ⟨i,f,_⟩ => False.elim (h ⟨i,f.1⟩)⟩,
    ⟨fun a => False.elim (q.1 a.1),fun ⟨i,f,_⟩ => False.elim (h ⟨i,f.1⟩)⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
