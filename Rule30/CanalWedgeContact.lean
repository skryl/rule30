import Rule30.CanalWedgeOutcome

namespace Rule30.Coupler.Wedge.Drain
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Copper.Pad (program)
open Copper.Loop (pairs token sizePairs Setup)
open Pulse (Word)
open Queue.Binary (age body elapsed)
open Queue.Flare.Focus.Path (live state plus successor)
set_option maxRecDepth 6000
set_option Elab.async false

/-! Interface for a station which actually receives the four values.
The generated head is its easternmost site. -/
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Repetition
variable (n : Nat) (l : Label)

def port (w : Word) : Word := [w[11]?.getD false,w[9]?.getD false,
                                  w[6]?.getD false,w[0]?.getD false]

theorem output : port (current n l (count n)).tape=[!l.d,!l.c,!l.b,l.a] := by
  rw [generated]
  rfl

def sockets (x : Row) (r : Int) : Word := [x (r+33),x (r+34),x (r+35),x (r+36)]

theorem accepts {x : Row} {r : Int}
    (h : sockets x r=port (current n l (count n)).tape) :
    input x r=shine l := by
  rw [output,sockets] at h
  simp only [List.cons.injEq,and_true] at h
  rw [input,h.1,h.2.1,h.2.2.1,h.2.2.2]
  rfl

theorem delivered {x : Row} {r : Int} (j : Nat) (a : Ready x r)
    (h : sockets x r=port (current n l (count n)).tape) :
    Failed (run x) (r-41*↑j) ↔ Halts CTS.next CTS.halted (Pad.first (tape n l)) := by
  rw [a.heard,accepts n l h,iffShine]

end Rule30.Coupler.Wedge.Drain
