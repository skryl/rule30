import Rule30.WatchHeadCanalPrimeWireResult
import Rule30.WatchHeadCanalChimeLeadIdle

/-! The prepared unbounded command prelude also preserves the
single passing delivery and its veto. Its installation computes
a launch window in advance. The receiver itself checks no time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
open Watched.Control.Seven.Edge
open Sound Chime.Lead

variable (xs : List Letter) (w : Chime.Input)

def contactTime := Chime.Lead.stage xs+time (Chime.Lead.depth (Chime.Lead.stage xs))
def late (v : Bool) (i : Nat) :=
  if i<contactTime xs then Chime.Lead.history xs w i
  else run (trial (Chime.Lead.history xs w (contactTime xs)) 6 v) (i-contactTime xs)

theorem aligned : contactTime xs+21=Chime.Lead.alarmDate xs ∧
    contactTime xs+13=Port.test (Chime.Lead.attempts xs) := by
  unfold contactTime Chime.Lead.alarmDate Chime.stamp Chime.Lead.depth time Port.test Chime.Lead.attempts
  omega

theorem reading :
    Chime.Lead.history xs w (contactTime xs)=receive (Chime.Lead.depth (Chime.Lead.stage xs)) w :=
  Chime.Lead.after xs w _

theorem early (j : Nat) (h : Port.test j<contactTime xs ∨ w≠Chime.key) :
    packet 0 (Chime.Lead.history xs w (Port.test j))=Prime.idle := by
  by_cases l : Port.test j<Chime.Lead.stage xs
  · rw [Chime.Lead.shared _ _ _ (by rw [Chime.Lead.displayTime];omega)]
    exact Chime.Lead.idle xs true _ (by omega)
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [e,Chime.Lead.after]
  apply unique _ _ (by unfold Chime.Lead.depth;omega)
  · unfold contactTime at h
    rcases h with z|z
    · left;omega
    exact Or.inr z
  unfold Port.test at e
  unfold Chime.Lead.depth;omega

theorem later (v : Bool) (i : Nat) :
    late xs w v (Chime.Lead.stage xs+i)=forced (Chime.Lead.depth (Chime.Lead.stage xs)) w v i := by
  rw [late,reading,forced,contactTime]
  simp only [Nat.add_lt_add_iff_left]
  split
  · exact Chime.Lead.after _ _ _
  rw [show Chime.Lead.stage xs+i-(Chime.Lead.stage xs+time (Chime.Lead.depth (Chime.Lead.stage xs)))=i-time (Chime.Lead.depth (Chime.Lead.stage xs)) by omega]
  rfl

theorem unaltered : late xs w (Chime.Lead.history xs w (contactTime xs) 6)=Chime.Lead.history xs w := by
  funext i
  by_cases l : i<Chime.Lead.stage xs
  · rw [late,if_pos (by unfold contactTime;omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [later,Chime.Lead.after,reading,natural]

private theorem initial (v : Bool) (i : Nat) (l : i<Chime.Lead.stage xs) :
    face (late xs w v i)=beat i := by
  rw [late,if_pos (by unfold contactTime;omega),Chime.Lead.shared _ _ _ (by rw [Chime.Lead.displayTime];omega)]
  exact Chime.Lead.ordinary xs _ _ (by omega)

theorem kept : regular 0 (late xs w true) := by
  intro i
  by_cases l : i<Chime.Lead.stage xs
  · exact initial xs w _ _ l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [later,silent,Chime.Lead.phaseEq,Nat.add_zero]

theorem cut : Broken 0 (late xs w false) (Chime.Lead.alarmDate xs) := by
  have l := Wire.trigger (Chime.Lead.depth (Chime.Lead.stage xs)) w
  have u : Chime.Lead.alarmDate xs=Chime.Lead.stage xs+arrival (Chime.Lead.depth (Chime.Lead.stage xs)) w := by
    unfold Chime.Lead.alarmDate arrival Chime.stamp time wait Chime.Lead.depth
    rw [if_neg (by omega)]
    omega
  rw [u]
  refine ⟨by have := l.delay;omega,?_,?_,?_⟩
  · intro i h
    by_cases p : i<Chime.Lead.stage xs
    · exact initial xs w _ _ p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
    rw [later,l.before _ (by omega),Chime.Lead.phaseEq,Nat.add_zero]
  · rw [Nat.add_zero,←Chime.Lead.phaseEq]
    exact l.expected
  rw [later];exact l.actual

theorem prelude :
    let y := Chime.Lead.history xs w (contactTime xs)
    (∀j,Port.test j<contactTime xs → packet 0 (Chime.Lead.history xs w (Port.test j))=Prime.idle) ∧
    packet 0 y=(if w=Chime.key then prime else Prime.idle) ∧
    accepts (packet 0 y)=true ∧ (y 6=false ↔ w=Chime.key) ∧
    late xs w (y 6)=Chime.Lead.history xs w ∧ regular 0 (late xs w true) ∧
    Broken 0 (late xs w false) (Chime.Lead.alarmDate xs) := by
  refine ⟨fun j l => early xs w j (Or.inl l),?_,?_,?_,unaltered xs w,kept xs w,cut xs w⟩
  · rw [reading];exact signal _ _ (by unfold Chime.Lead.depth;omega)
  · rw [reading];exact (readout _ _).1
  rw [reading];exact (readout _ _).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
