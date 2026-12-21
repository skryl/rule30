import Rule30.LampStopCarrier29RimQuarterRegister
import Rule30.LampStopCarrier29RimQuarterBoard

/-! The incoming high quotient increments a live three-bit register once
per unit. Its next update depends jointly on the register and two
different digits of the incoming count. -/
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

namespace Adjust.Quarter.Register
open Rearm (Machine West preload)

variable {x : Row} {n k j w : Nat} {d : Bool} {s : RingScan.Tape}

def time (d : Bool) (j : Nat) := base d+116*j

def start (d : Bool) (w : Nat) (s : RingScan.Tape) :=
  preload (Threshold.wait d) (Rec.concat (code w).testBit 9 s)

structure Active (x : Row) (n : Nat) (d : Bool) (k w : Nat) : Prop where
  carry : Report x n d k
  initial : Data (frame x (base d)) n (code w)

theorem activate (l : 2≤n) (h : Report x n d k) (e : West x n=start d w s) :
    Active x n d k w := by
  have p : Shows x n (Threshold.wait d) := by
    intro i r
    have u : i<base d := by simpa [Threshold.wait] using r
    simp only [Threshold.wait,List.getElem_map,List.getElem_range]
    exact h.silent i (by unfold departure;omega)
  have g := Rearm.release (s:=Rec.concat (code w).testBit 9 s) l p e
  rw [show (Threshold.wait d).length=base d by simp [Threshold.wait]] at g
  refine ⟨h,?_⟩
  intro i o
  change West (frame x (base d)) n i=_
  rw [g,Rec.concat,if_pos o]

theorem Active.increment (a : Active x n d k w) (u : j≤lag d k) :
    Data (frame x (time d j)) n (code (w+j)) := by
  induction j with
  | zero => exact a.initial
  | succ j ih =>
    have h : Shows (frame x (time d j)) n Threshold.untouched := by
      intro i l
      have z : i<116 := by simpa [Threshold.untouched] using l
      simp only [Threshold.untouched,List.getElem_map,List.getElem_range]
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
      have g := a.carry.silent (time d j+i) (by unfold departure time;omega)
      exact g.trans (beat_congr (by unfold time shift base;cases d <;> simp <;> omega))
    have f := (ih (by omega)).run h
    rw [inc,show Threshold.untouched.length=116 by simp [Threshold.untouched],←Ruler.add,
      show time d j+116=time d (j+1) by unfold time;omega] at f
    exact f

theorem Active.add (a : Active x n d k w) (u : j≤lag d k) :
    read (frame x (time d j)) n=(w+j)%8 := by
  rw [(a.increment u).decoded,decoded]

theorem Active.process (a : Active x n d k w) {t : Nat} (u : t≤48) :
    Data (frame x (departure d k+t)) n (after (w+lag d k) (odd k) (lowBit d k) t) := by
  have h : Data (frame x (departure d k)) n (code (w+lag d k)) := a.increment (Nat.le_refl _)
  rw [Ruler.add]
  exact h.until a.carry.fresh (by
    rw [show (marker (odd k) (lowBit d k)).length=48 by
      generalize odd k=b;generalize lowBit d k=e;cases b <;> cases e <;> decide]
    exact u)

theorem Active.update (a : Active x n d k w) :
    read (frame x (departure d k+8)) n=change (w+lag d k) (odd k) (lowBit d k) ∧
    frame x (departure d k+8) (-↑(n+8:Nat))=
      (frame x (departure d k) (-↑(n+8:Nat)) ^^ mask ((w+lag d k)%8) (odd k) (lowBit d k)) := by
  have h := a.process (show 8≤48 by decide)
  have p : Data (frame x (departure d k)) n (code (w+lag d k)) := a.increment (Nat.le_refl _)
  have e := eight (w+lag d k) (odd k) (lowBit d k)
  rw [h.decoded,h 8 (by decide),p 8 (by decide)]
  exact ⟨e.1,e.2.2.2.2⟩

def attach (d : Bool) (w : Nat) (s : RingScan.Tape) := mount d (start d w s)

theorem fitted (h : Machine x n k (attach d w s)) :
    Active x (n+9717) d k w := by
  obtain ⟨_,f,g⟩ := attached (s:=start d w s) h
  exact activate (by omega) f g

end Adjust.Quarter.Register
end Rule30.LampStop.Carrier29.Rim
