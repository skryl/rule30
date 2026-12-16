import Rule30.WatchHeadCanalMeterThirteenCycleBoot

/-! The continuing orbits use three fixed readouts every thirteen
ticks. Both writes of a continuing round have concrete payloads. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Data Start Port)

def Waiting (y : Nat → Row) :=
  (∀i,Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0) ∧ ∀j,Port (y (date j)) false

variable {x : Row} {y : Nat → Row} {p q r : Data} {j t : Nat}

theorem portValue {b : Bool} (a : Port x b) : two x=if b then pair else solo := by
  have e : x (-3)=false := a.1 3
  have u : x 6=(!b) := (a.2 5 (by decide)).symm.trans (by cases b <;> decide)
  rw [two,e,u]
  cases b <;> rfl

theorem Waiting.live (a : Waiting y) (j : Nat) : Live y j := by
  have h := a.1 (date j+5)
  have l : Lower (y (date j+5)) 0 11 := h.1.phase (by unfold date;omega)
  have d : y (date j+5) 1=false := Bool.eq_false_iff.mpr fun e => h.2 ⟨l.current,e⟩
  have u : Lower (y (date j+12)) 0 5 := (a.1 _).1.phase (by unfold date;omega)
  have e : y (date j+12) (-2)=true := u 2
  exact ⟨portValue (a.2 j),by rw [zero,d];rfl,by rw [one,e];rfl⟩

theorem Waiting.low (a : Waiting y) (i : Nat) : y i (-3)=beat 3 i := (a.1 i).1 3

private theorem secure (a : Start x p) (q : Data) (h : Two.positive r=false)
    (u : Two.stop r≤t) : Locked (Two.path x q r t) 0 (11+t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  clear u
  induction k with
  | zero => exact (a.flow q r (by have := Two.length r;omega) (by omega)).lock h
  | succ k ih =>
    rw [show Two.stop r+(k+1)=Two.stop r+k+1 by omega,Two.future _ _ _
      (by have := Two.length r;omega),show 11+(Two.stop r+k+1)=11+(Two.stop r+k)+1 by omega]
    exact ih.step.2

theorem waiting (a : Start x p) (q : Data) (h : Two.positive r=false) :
    Waiting (Two.path x q r) := by
  refine ⟨fun i => ⟨a.quiet q r h i,a.dark q r h i⟩,fun k => ?_⟩
  cases k with
  | zero =>
    have e := (a.flow q r (by decide) (Two.length r)).port
    rw [h] at e
    exact e
  | succ k =>
    have l : Two.stop r≤date (k+1) := by
      unfold Two.stop date
      rw [h]
      split <;> first | omega | split <;> omega
    obtain ⟨g,z,e,u⟩ := secure a q h l
    have s : ∀v∈Canal.safe 6,v%2^6=44 := by decide +kernel
    rw [show (11+date (k+1))%13=6 by unfold date;omega] at e
    refine ⟨g.phase (by unfold date;omega),?_⟩
    intro i v
    change (44:Nat).testBit i=_
    rw [←s z e,Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and]
    exact u _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
