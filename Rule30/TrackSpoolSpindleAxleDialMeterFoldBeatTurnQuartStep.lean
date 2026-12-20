import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartBits

/-!
The packed computation describes one ordinary Rule 30 orbit
for each choice of the script and the three register bits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

def Clocked (z : Row) (p : Script) :=
  ∀t,Has (frame z t) 57 2 (clock (phase p+t))
def Lane (z : Row) (s : Reg) (v : Nat) :=
  ∀i,i<51 → see s v i=z (6+↑i)

variable {z : Row} {s : Reg} {p : Script} {v k t : Nat}

theorem Clocked.later (h : Clocked z p) (m : Nat) : Clocked (frame z (96*m)) p := by
  intro r
  rw [←Ruler.add,clock,show (phase p+r)%96=(phase p+(96*m+r))%96 by omega]
  exact h _

theorem feed (a : Lane z s v) (b : Has z 57 2 (clock (phase s.script+t)))
    (i : Nat) (l : i<53) :
    see s (Plan.Packed.join 128 51 v (wire t)) i=z (6+↑i) := by
  by_cases q : i<51
  · rw [see,Plan.Packed.join_left (range s) q]
    exact a i q
  rw [see,Plan.Packed.join_right (by omega)]
  exact (drives s t (i-51) (by omega)).trans (by
    rw [b _ (by omega),show (57:Int)+↑(i-51)=6+↑i by omega])

theorem travel (h : Clocked z s.script) (p : Lane z s v) (t : Nat) :
    Lane (frame z t) s (go v t) := by
  induction t with
  | zero => rw [go,Ruler.origin];exact p
  | succ t ih =>
    intro i l
    have a := feed ih (h t)
    rw [go,see,Plan.Packed.update_bit,HiddenTile.advance]
    simp only [see] at a
    rw [a i (by omega),a (i+1) (by omega),a (i+2) (by omega)]
    congr 2 <;> omega

theorem clip (h : Clocked z s.script) (p : Lane z s v) (t : Nat) :
    Lane (frame z t) s (sample v t) := by
  intro i l
  have q := range s
  rw [sample,see,Plan.Packed.bit,Nat.testBit_and,Plan.Packed.ones_bit,
    decide_eq_true (by omega),Bool.and_true]
  exact travel h p t _ l

theorem block (h : Clocked z s.script) (p : Lane z s (trace 0)) (l : k≤16) :
    Lane (frame z (768*k)) s (trace k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact p
  | succ k ih =>
    have g := h.later (8*k)
    rw [show 96*(8*k)=768*k by omega] at g
    rw [Nat.mul_succ,Ruler.add,
      ←show sample (trace k) 768=trace (k+1) from checked ⟨k,by omega⟩]
    exact clip g (ih (by omega)) _

theorem step (h : Clocked z s.script) (p : Has z 6 51 s.seed) :
    Clocked (frame z 12288) s.next.script ∧ Has (frame z 12288) 6 51 s.next.seed := by
  have r : Lane z s (trace 0) := by
    intro i l
    exact (edges s.script s.lo s.dir s.hi ⟨i,l⟩).1.trans (p _ l)
  refine ⟨?_,?_⟩
  · unfold Clocked
    simp only [Reg.next,steady]
    exact h.later 128
  intro i l
  exact (edges s.script s.lo s.dir s.hi ⟨i,l⟩).2.symm.trans
    (block h r (k:=16) (by decide) i l)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
