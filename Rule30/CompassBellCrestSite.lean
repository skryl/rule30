import Rule30.CompassBellCrestRecord

/-!
The crossing and the outgoing post can be followed in chronological
order. A continuing pulse and a collision are distinguished by one
literal written cell. A pulse which died earlier does not enable
this test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def arrives (d : Word) (x : Row) (f : Nat → Nat) (t : Nat) :=
  start d (frame x t) ∧ HeadContact.Reaches (frame x t) (origin d) (f t)

def time (f : Nat → Nat) (t : Nat) := t+(f t+1)/2
def site (d : Word) (f : Nat → Nat) (t : Nat) : Int := origin d-↑(f t)+↑(time f t)

def report (d : Word) (x : Row) (f : Nat → Nat) (t : Nat) :=
  arrives d x f t ∧ run x (time f t) (site d f t)=true

variable {d : Word} {x : Row} {f : Nat → Nat} (h : Trace d x f) (t : Nat)
include h

theorem Trace.pos : 0<f t := by
  induction t with
  | zero => exact h.first.1
  | succ t ih =>
    by_cases l : advances d x f t
    · exact (h.move t l).1
    rwa [h.hold t l]

theorem Trace.next :
    f t≤f (t+1) ∧ (f t<f (t+1) ↔ advances d x f t) := by
  by_cases e : advances d x f t
  · have y := (h.move t e).2.2
    have l : f t<f (t+1) := by
      rcases Nat.lt_trichotomy (f t) (f (t+1)) with u|u|u
      · exact u
      · have a := e.2.2
        rw [u,y.2] at a
        contradiction
      have a := e.2.1 (f (t+1)) (h.pos _) u
      rw [y.2] at a
      contradiction
    exact ⟨Nat.le_of_lt l,fun _ => e,fun _ => l⟩
  rw [h.hold t e]
  simp [e]

theorem Trace.walk :
    time f t<time f (t+1) ∧
    site d f (t+1)-site d f t≤↑(time f (t+1))-↑(time f t) ∧
    site d f t-site d f (t+1)≤↑(time f (t+1))-↑(time f t) := by
  have a := (h.next t).1
  unfold site time
  omega

theorem Trace.cell : report d x f t ↔ advances d x f t := by
  rw [report,arrives,advances,passes,and_assoc]
  apply and_congr_right
  intro s
  apply and_congr_right
  intro c
  have g := (HeadContact.reaches_iff s.high).mp c
  rw [g.read s.high (h.pos t)]
  have y := g.complement s.high (h.pos t)
  rw [HeadContact.write,←Ruler.add] at y
  change frame x (t+(f t+1)/2) (origin d-↑(f t))=true ↔ _
  rw [y,Bool.not_eq_true']

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
