import Rule30.CompassBellApertureSevenSoundRelayGate
import Rule30.CompassBellApertureSevenSoundFeed
import Rule30.CompassBellApertureSevenSoundMinimal

/-! A controller can be inserted before the oscillator. Its initial
register is set by one unconstrained cell at the contact time.
One may change that cell or the entire region to its east. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
open Rule30.Pulse.Five (Formula)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Packet (Has)

def stage (t n : Nat) := t+ticks n
def port (t n : Nat) := Shell.base (stage t n) 0
def zero (t n : Nat) := port t n+33+shift n
def pin (t n : Nat) := zero t n+7
def answer (t n : Nat) : Row := fun i =>
  Canal.lay (port t n) 6 Shell.plate (i+(port t n+33))

def target (t : Nat) (w : List Bool) : Row := fun i =>
  prep w (answer t w.length) (i-zero t w.length)

def Ready (x : Row) (t : Nat) (w : List Bool) :=
  ∀ i<pin t w.length,run x t i=target t w i

variable {x y : Row} {t : Nat} {w : List Bool}

theorem change (h : Ready x t w) (a : ∀ i<pin t w.length,run y t i=run x t i) :
    Ready y t w := fun i l => (a i l).trans (h i l)

theorem deliver (h : Ready x t w) :
    Shell.At x (stage t w.length) 0
      (accept (Rule30.Two.Feedback.Five.eval w (initial (run x t (pin t w.length))))) := by
  let s : Row := fun i => run x t (i+zero t w.length)
  have p : pins s w (answer t w.length) := by
    intro i l
    rw [show s i=run x t (i+zero t w.length) from rfl,h _ (by unfold pin;omega),
      target,Int.add_sub_cancel]
  obtain ⟨g,r⟩ := terminal p
  have e (i : Int) :
      out s w.length i=run x (stage t w.length) (i+(port t w.length+33)) := by
    unfold out
    rw [show s=(fun z => run x t (z- -zero t w.length)) from by
      funext z;unfold s;congr 1]
    rw [Recurrent.translate,←run_add,stage]
    congr 1
    unfold zero;omega
  have l (i : Int) (hi : i<port t w.length+33) :
      run x (stage t w.length) i=Canal.lay (port t w.length) 6 Shell.plate i := by
    have u := g (i-(port t w.length+33)) (by omega)
    rwa [e,answer,Int.sub_add_cancel] at u
  change Shell.Input (run x (stage t w.length)) (port t w.length) _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [l _ (by omega)]
    exact Canal.lower _ _ _ i
  · intro i hi
    rw [l _ (by omega)]
    exact (Canal.upper _ _ _ i).symm
  rw [e,Int.zero_add] at r
  rw [r,show s 7=run x t (pin t w.length) by unfold s pin;rw [Int.add_comm]]

variable {α : Type} {f : Formula α} {v : α → Bool}

theorem signal (h : Ready x t (program f v)) :
    Shell.At x (stage t (count f)) 0
      (run x t (pin t (count f)) && f.eval v) := by
  have g := deliver h
  rwa [length,readout] at g

theorem fires (h : Ready x t (program f v)) :
    (alarmBit.eventually x ↔ run x t (pin t (count f))=true ∧ f.eval v=true) ∧
    (Failed x ↔ run x t (pin t (count f))=true ∧ f.eval v=true) ∧
    (Two.alarm.eventually x ↔ run x t (pin t (count f))=true ∧ f.eval v=true) := by
  obtain ⟨g,r⟩ := Shell.verdict (signal h)
  exact ⟨g.trans (iff_of_eq (Bool.and_eq_true _ _)),r.trans (iff_of_eq (Bool.and_eq_true _ _)),
    (Two.output (signal h)).1.trans (iff_of_eq (Bool.and_eq_true _ _))⟩

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
