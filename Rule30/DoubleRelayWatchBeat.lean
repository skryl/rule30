import Rule30.DoubleRelayWatchColumnTransfer
import Rule30.CompassQueueFlareHeartbeat

/-! One stationary trace for every nonhalting input. A first missing
high on the same column identifies the exact halting input. -/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Column
set_option Elab.async false

def machine (a y : Nat) := encoder.row (word a y)
def samples (a y t : Nat) := run (machine a y) t 2

theorem setup (a y : Nat) : Armed (machine a y) (site 0) := by
  rw [machine,row]
  exact equipped _

theorem sounds (a y : Nat) :
    (∃ t, Heartbeat.lost (machine a y) t) ↔ y%2=0 ∧ a=0 :=
  (Heartbeat.local_test (setup a y)).trans (pair a y).2.2.2.1

theorem waiting (a y : Nat) (h : ¬(y%2=0 ∧ a=0)) (t : Nat) :
    samples a y t=Heartbeat.high 0 t := by
  have s := setup a y
  refine Heartbeat.forever s (fun w => h ?_) _
  exact (pair a y).2.2.2.1.mp ((Column.equivalence s).mpr w)

theorem firstLost (a y t : Nat) :
    Heartbeat.breaks (machine a y) t ↔ y%2=0 ∧ a=0 ∧ t=date (y+14)+1 := by
  have s := setup a y
  have p (e : y%2=0) (z : a=0) : initialPair (machine a y) (date (y+14)) := by
    subst a
    have k : (quick 0 y).age=y+14 := by
      change y+1+13*(Nat.log2 0+1)=y+14
      rw [Nat.log2_zero]
    rw [←k]
    exact ((pair 0 y).2.2.2.2.1 e rfl).1
  constructor
  · intro b
    obtain ⟨e,z⟩ := (sounds a y).mp ⟨t,b.1⟩
    refine ⟨e,z,?_⟩
    cases t with
    | zero => have := b.1.1;omega
    | succ t =>
      have f := (Heartbeat.pair_time s).mp b
      have g := p e z
      rcases Nat.lt_trichotomy t (date (y+14)) with l|l|l
      · exact False.elim (g.2 _ l f.1)
      · rw [l]
      exact False.elim (f.2 _ l g.1)
  rintro ⟨e,z,rfl⟩
  exact (Heartbeat.pair_time s).mpr (p e z)

/-- Invert the three arithmetic progressions of first missing ticks. -/
def recover (t : Nat) : Nat :=
  let r := if t%55=39 then 3*((t-314)/55)
    else if t%55=17 then 3*((t-237)/55)+1 else 3*((t-160)/55)+2
  r-14

theorem inverse (y : Nat) : recover (date (y+14)+1)=y := by
  let k := (y+14)/3
  have r : y+14=3*k ∨ y+14=3*k+1 ∨ y+14=3*k+2 := by unfold k;omega
  rcases r with r|r|r
  · have e : date (y+14)+1=55*k+314 := by rw [r];unfold date lag index;omega
    rw [e,recover,if_pos (by omega)]
    omega
  · have e : date (y+14)+1=55*k+237 := by rw [r];unfold date lag index;omega
    rw [e,recover,if_neg (by omega),if_pos (by omega)]
    omega
  have e : date (y+14)+1=55*k+160 := by rw [r];unfold date lag index;omega
  rw [e,recover,if_neg (by omega),if_neg (by omega)]
  omega

theorem decoded {a y t : Nat} (h : Heartbeat.breaks (machine a y) t) :
    (a,y)=(0,recover t) := by
  obtain ⟨_,z,e⟩ := (firstLost a y t).mp h
  rw [z,e,inverse]

theorem separates {a y b z : Nat} (h : samples a y=samples b z)
    (ha : y%2=0 ∧ a=0) : (a,y)=(b,z) := by
  have k := (firstLost a y _).mpr ⟨ha.1,ha.2,rfl⟩
  have e : ∀ i, run (machine a y) i 2=run (machine b z) i 2 :=
    fun i => congrFun h i
  have l : Heartbeat.breaks (machine b z) (date (y+14)+1) := by
    simpa only [Heartbeat.breaks,Heartbeat.lost,e] using k
  exact (decoded k).trans (decoded l).symm

theorem traces (a y b z : Nat) : samples a y=samples b z ↔
    (a,y)=(b,z) ∨ (¬(y%2=0 ∧ a=0) ∧ ¬(z%2=0 ∧ b=0)) := by
  constructor
  · intro h
    by_cases u : y%2=0 ∧ a=0
    · exact Or.inl (separates h u)
    by_cases v : z%2=0 ∧ b=0
    · exact Or.inl (separates h.symm v).symm
    exact Or.inr ⟨u,v⟩
  rintro (e|⟨u,v⟩)
  · cases e;rfl
  funext i
  exact (waiting _ _ u i).trans (waiting _ _ v i).symm

end Rule30.Two.Feedback.Five.Watch.Window
