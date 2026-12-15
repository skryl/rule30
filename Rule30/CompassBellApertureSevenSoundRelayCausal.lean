import Rule30.CompassBellApertureSevenSoundRelayQueue
import Rule30.TwoFeedbackFiveWire

/-! The eastern contact and every control literal occupy real
cells. A flip of the contact on an otherwise successful run keeps
the oscillator in phase forever, including the processing time. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
open Rule30.Pulse.Five (Formula)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell

variable {x : Row} {t : Nat} {α : Type} {f : Formula α} {v : α → Bool}
def edited (x : Row) (t n : Nat) := flipCell (run x t) (pin t n)

private theorem antecedent (x : Row) (t n : Nat) :
    ∃y,run y t=edited x t n := by
  refine ⟨Canal.Latch.fit x t (pin t n) (edited x t n),?_⟩
  funext i
  rw [(Canal.Latch.fitted x t (pin t n) (edited x t n)).1]
  change (if i≤pin t n then edited x t n i else run x t i)=_
  split
  · rfl
  rw [edited,flipCell,Rotor.Front.Pair.Compass.Queue.Tower.trial,if_neg (by omega)]

theorem single (x : Row) (t n : Nat) (i : Int) :
    edited x t n i≠run x t i ↔ i=pin t n := by
  by_cases h : i=pin t n <;>
    simp [edited,flipCell,Rotor.Front.Pair.Compass.Queue.Tower.trial,h]

theorem reroute (h : Ready x t (program f v)) :
    ∃ y,run y t=edited x t (count f) ∧
    Shell.At y (stage t (count f)) 0 ((!run x t (pin t (count f))) && f.eval v) := by
  obtain ⟨y,e⟩ := antecedent x t (count f)
  refine ⟨y,e,?_⟩
  have a : Ready y t (program f v) := RelayGate.change h (by
    intro i l
    rw [length] at l
    rw [e]
    exact Decidable.byContradiction (fun u => Int.ne_of_lt l ((single x t _ i).mp u)))
  have g := signal a
  rwa [e,edited,flipCell,Rotor.Front.Pair.Compass.Queue.Tower.trial,if_pos rfl] at g

theorem mute (h : Ready x t (program f v)) (u : run x t (pin t (count f))=true) :
    let y := edited x t (count f)
    Landing.InPhase y t ∧ ¬alarmBit.eventually y ∧ ¬Two.alarm.eventually y := by
  obtain ⟨y,e,a⟩ := reroute h
  rw [u] at a
  have r := Shell.silent a
  have q := (Two.output a).1
  dsimp only
  rw [←e]
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [←run_add];exact r _
  · rintro ⟨i,p⟩
    rw [←run_add] at p
    exact r.safe.1 ⟨_,p⟩
  rintro ⟨i,p⟩
  rw [←run_add] at p
  exact Bool.false_ne_true (q.mp ⟨_,p⟩)

def wire (t n i : Nat) := zero t n-18*↑i-1

theorem literal {w : List Bool} (h : Ready x t w)
    {u z : List Bool} {b : Bool} (e : w=u++b::z) :
    run x (t+39*u.length) (wire t w.length u.length)=b := by
  let s : Row := fun i => run x t (i-zero t w.length*(-1))
  have p : pins s w (answer t w.length) := by
    intro i l
    rw [show s i=run x t (i-zero t w.length*(-1)) from rfl,h _ (by unfold pin;omega),
      target,show i-zero t w.length*(-1)-zero t w.length=i by omega]
  have q := start p
  rw [e] at q
  have g := q.execute.command
  unfold Recurrent.frame s at g
  rw [Recurrent.translate,←run_add] at g
  unfold wire
  refine Eq.trans ?_ g
  congr 1 <;> omega

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
