import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCheck
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadPort

/-! Repeated consumption at fixed fourteen-tick cadence, with literal register reads. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 7000
set_option maxHeartbeats 3100000

abbrev Script := List Cmd
def program : Script → Stream → Stream
  | [],p => p
  | a::s,p => input a (program s p)
def execute : Script → Reg → Reg
  | [],r => r
  | a::s,r => execute s (action a r)
def read (x : Row) (t : Nat) (j : Int) : Reg := ⟨ray x t (j+8),ray x t (j+16)⟩
def Trace (x : Row) (t : Nat) (j : Int) (r : Reg) (s : Script) :=
  ∀u v,s=u++v → read x (t+14*u.length) (j+6*(u.length:Int))=execute u r

variable {x : Row} {t : Nat} {j : Int} {p q : Stream} {r : Reg} {a : Cmd} {s u v : Script}

theorem Slot.readout (g : Slot x t j p r) : read x t j=r := by
  rw [read,g.raw.1,g.raw.2]

theorem Slot.next (g : Slot x t j (input a p) r) :
    Slot x (t+14) (j+6) p (action a r) := by
  obtain ⟨d,h⟩ := g.fed.take
  rw [length] at h
  have w := sweep d
  rw [length,g.panel] at w
  exact ⟨h,w.trans (valid a _ _ _ _ _ _ _ _)⟩

theorem Slot.execute (g : Slot x t j (program s p) r) :
    Slot x (t+14*s.length) (j+6*↑s.length) p (Quad.execute s r) := by
  induction s generalizing t j r with
  | nil => simpa [program,Quad.execute] using g
  | cons a s ih =>
    rw [List.length_cons,Quad.execute,
      show t+14*(s.length+1)=t+14+14*s.length by omega,
      show j+6*↑(s.length+1:Nat)=j+6+6*↑s.length by omega]
    exact ih g.next

theorem together (u v : Script) (p : Stream) :
    program (u++v) p=program u (program v p) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,program,program,ih]

theorem Slot.trace (g : Slot x t j (program s p) r) : Trace x t j r s := by
  intro u v e
  rw [e,together] at g
  exact g.execute.readout

theorem shift (s : Script) (p : Stream) :
    skip (14*s.length) (program s p)=lower (3*s.length) p := by
  induction s with
  | nil => funext i;simp [skip,program,lower]
  | cons a s ih =>
    rw [List.length_cons,program,input,
      show 14*(s.length+1)=(pulses a).length+14*s.length by rw [length];omega,
      skip_add,skip_lower,skip_cat,skip_lower,ih,
      show 3*(s.length+1)=3*s.length+3 by omega,lower_add]

theorem forced {n : Nat} (g : Same n p q) (s : Script) :
    Same (11*s.length+n) (program s p) (program s q) := by
  induction s with
  | nil => simpa [program] using g
  | cons a s ih =>
    rw [program,program,input,input,List.length_cons]
    exact (ih.cat (pulses a)).lower (k:=3) (by rw [length];omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
