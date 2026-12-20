import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartReturn
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulsePersist

/-!
A one-cell intervention on a running program can change data,
direction or instructions. The response uses the actual row and
keeps the clock. The comparison header only enters the proof.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Ruler (frame)
open HiddenTile.Relay (put)
open Packet (Has)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

def Change (u v : Reg) (m : Nat) :=
  m<51 ∧ phase u.script=phase v.script ∧
    ∀i : Fin 51,v.seed.testBit i.val=(u.seed.testBit i.val ^^ decide (i.val=m))
def trial (s : Reg) (k m : Nat) :=
  Pulse.alter (poll (board s) k) (site k+↑m)
def resume (s : Reg) (k m r : Nat) := Rule30.run (trial s k m) (time r)

variable {s v u : Reg} {k m : Nat} {z : Row}

theorem only (s : Reg) (k m : Nat) (i : Int) :
    trial s k m i≠poll (board s) k i ↔ i=site k+↑m := Pulse.one _ _ _

theorem Change.east (h : Change u v m) (i : Int) (l : 6≤i) :
    board v i=(board u i ^^ decide (i=6+↑m)) := by
  simp only [board,if_neg (show ¬i<6 by omega)]
  split
  · have a := h.2.2 ⟨(i-6).toNat,by omega⟩
    dsimp only at a
    rwa [show decide ((i-6).toNat=m)=decide (i=6+↑m) by
      apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega] at a
  have a := h.1
  rw [bank,bank,h.2.1,decide_eq_false (by omega : i≠6+↑m),Bool.xor_false]

theorem Change.place (h : Change (exec s k) v m) :
    Fits (view (trial s k m) (↑(time k))) v := by
  intro i l
  rw [h.east i l,←returns s k i l,frame,view,trial,Pulse.alter,put,poll,
      show ↑(time k)+i=i+↑(time k) by omega]
  split
  · rename_i e
    rw [decide_eq_true (by unfold site at *;omega),Bool.xor_true,e]
  rw [decide_eq_false (by unfold site at *;omega),Bool.xor_false]

theorem Change.future (h : Change (exec s k) v m) (r : Nat) :
    Fits (view (resume s k m r) (↑(time (k+r)))) (exec v r) := by
  have a := h.place.after r
  rw [focus] at a
  intro i l
  have b := a i l
  rw [view,frame,show ↑(time k)+i+↑(time r)=↑(time (k+r))+i by unfold time;omega] at b
  exact b

theorem Change.sample (h : Change (exec s k) v m) (r : Nat) :
    Has (resume s k m r) (site (k+r)) 51 (exec v r).seed := by
  intro i l
  have a := h.future r (6+↑i) (by omega)
  rw [view,show ↑(time (k+r))+(6+↑i)=site (k+r)+↑i by unfold site;omega] at a
  exact ((init (exec v r)).2 i l).trans a.symm

theorem Change.impact (h : Change (exec s k) v m) (r : Nat) :
    let x := resume s k m r
    let j := site (k+r)
    command x j=v.script.val.testBit (r%4) ∧
    heading x j=(exec v r).dir ∧
    Pulse.read x j=(exec v r).value ∧ Pulse.written x j=(exec v (r+1)).value := by
  obtain ⟨a,b,c,_,d,e,f⟩ := physical (h.sample r)
  exact ⟨c.trans (active v r),d,
    by rw [Pulse.read,a,b];rfl,by rw [Pulse.written,e,f];rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
