import Rule30.LampStopCarrier29RimPast
import Rule30.LampStopCarrier29SelectWord

/-! One fixed termination strip for any program that delivers the period-29 count.
No parameter of this tape uses the resulting register value. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Output
open Rearm (Machine West)
abbrev Script := Rearm.Select.Word

def tail : RingScan.Tape := fun i =>
  if i<3575 then Carrier29.cells (List.replicate 5 false) 0 i
  else if i<5410 then (Plate.divider.word 54).testBit (i-3575)
  else field 0 (i-5410)

variable {x : Row} {n k p T m : Nat}

private theorem segment {w : List Bool}
    (h : ∀i : Nat,i<715*w.length → x (-↑(n+i:Nat))=Carrier29.cells w p i) :
    Packed x n p w := by
  induction w generalizing n p with
  | nil => trivial
  | cons b w ih =>
    simp only [List.length_cons] at h
    refine ⟨?_,ih ?_⟩
    · intro i l
      rw [h _ (by omega),Carrier29.cells,if_pos l]
    intro i l
    rw [Nat.add_assoc,h _ (by omega),Carrier29.cells,if_neg (by omega),show 715+i-715=i by omega]

theorem slots (h : West x n=tail) : Packed x n 0 (List.replicate 5 false) := by
  apply segment
  intro i l
  change West x n i=_
  change i<3575 at l
  rw [h,tail,if_pos l]

theorem ready (h : West x n=tail) : Slot x (n+3575) 54 .divider := by
  intro i l
  change i<1835 at l
  rw [Nat.add_assoc]
  change West x n (3575+i)=_
  rw [h,tail,if_neg (by omega),if_pos (by omega),show 3575+i-3575=i by omega]

theorem loaded (h : West x n=tail) : Stock x (n+5410) 0 := by
  intro j i l
  change i<293 at l
  rw [show n+5410+293*j+i=n+(5410+(293*j+i)) by omega]
  change West x n (5410+(293*j+i))=_
  rw [h,tail,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,
    field,show (293*j+i)/293=j by omega,show (293*j+i)%293=i by omega]

theorem formed (h : Machine x n k tail) :
    Edge x (n+5410) 58 (3886+58*(k/2)) (burst (odd k)) := by
  have l := h.space
  have g := slots h.west
  have a := (h.live.through (u:=List.replicate 5 false) (v:=[]) l
    (by rw [List.append_nil];exact g)).1
  rw [List.length_replicate,show cost (List.replicate 5 false)=2440 by decide,
      show 29*k+2440=2440+29*k by omega] at a
  have f := amplify (i:=0) l h.live.active (h.live.packed g) (by decide)
  rw [←Ruler.add,show 29*k+488*5=2440+29*k by omega] at f
  have e := divide (by omega) a (u:=54) (by decide) f (ready h.west)
  rw [first,show 2440+58*(k/2)+1446=3886+58*(k/2) by omega] at e
  exact e

theorem launched (h : Machine x n k tail) :
    Wave x (n+5410) 0 (3886+58*(k/2)) (odd k) := by
  have f := formed h
  have e : Edge x (n+5410) 0 (3886+58*(k/2)) (burst (odd k)) :=
    ⟨by have := f.aligned;omega,fun r u => (f.prior r u).trans (mode_congr (by omega)),f.emit⟩
  exact follow e (by omega) (loaded h.west)

theorem live (h : Machine (frame x T) n k tail) (l : Back.guard T<m) :
    Stock x (n+5410+293*m) (Back.undo T+9*m) ∧
    Wave x (n+5410+293*m) (Back.undo T+9*m) (T+(3886+58*(k/2))+223*m)
      (odd k ^^ odd m) := Back.receive (loaded h.west) l (launched h)

def program (w : List Bool) (u : Script) := Rearm.arm w (u.install tail)
def time (w : List Bool) (u : Script) := Fan.base w+u.time
def cut (w : List Bool) (u : Script) := port w+u.size
def value (w : List Bool) (u : Script) := u.action (w.count true)

theorem deliver (w : List Bool) (u : Script) :
    Machine (frame (program w u) (time w u)) (cut w u) (value w u) tail := by
  rw [program,time,Ruler.add]
  exact u.run (Rearm.arm_read _ _)

end Output
end Rule30.LampStop.Carrier29.Rim
