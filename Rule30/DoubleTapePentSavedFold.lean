import Rule30.DoubleTapePentSavedRun
import Rule30.TwoFiveSaveFold

/-!
Write the full-adder result on two distinct rays. Each ray can
be changed independently. Both bits return to the same two
operand cells at the same phase on a common station clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved.Adder
open Two.Feedback
open Five.Save (Fold Bits Link adjust)
open Recurrent (frame translate)
set_option Elab.async false

def loop (u : Fold) : Loop := ⟨start.seq (u.device.seq stop)⟩
def write (x : Row) : Bits := ⟨!(run x 639 (-295)),run x 782 (-361)⟩
def low (x : Row) (e : Bool) := adjust (run x 639) (-295) e
def high (z : Row) (f : Bool) := adjust (run z 143) (-361) f
def changed (x : Row) (e f : Bool) := high (low x e) f
def observed (x : Row) (e f : Bool) : Bits := ⟨!(low x e (-295)),changed x e f (-361)⟩

theorem period (u : Fold) : (loop u).period=8245 := by
  change 5836+73*(start.seq (u.device.seq stop)).cost=8245
  rw [Five.Device.cost_seq,Five.Device.cost_seq,Fold.cost]
  rfl

theorem drift (u : Fold) : (loop u).drift=602 := by
  change 404+6*(start.seq (u.device.seq stop)).cost=602
  rw [Five.Device.cost_seq,Five.Device.cost_seq,Fold.cost]
  rfl

theorem action (u : Fold) (v : Bits) : (loop u).next (phase v)=phase (u.next v) := by
  change decode ((start.seq (u.device.seq stop)).action (label (phase v)))=_
  rw [Five.Device.apply_seq,enter,Five.Device.apply_seq,Fold.action,leave,decode_encode]

theorem adjusted (x : Row) (e : Bool) :
    adjust (run (entry x) 80) (-35) e=fun i => low x e (i-260) := by
  funext j
  rw [early]
  unfold localRow
  cases e <;> simp only [low,adjust,if_true,Bool.false_eq_true,if_false,Recurrent.toggle,
    translate,←run_add,show (j-260= -295)=(j= -35) by apply propext;omega]

theorem middle (x : Row) (e : Bool) :
    Fold.mid (entry x) e=localRow (low x e) 128 356 := by
  funext j
  rw [Fold.mid,Five.Save.settle,adjusted,translate,localRow]
  congr 1;omega

theorem seen (x : Row) (e f : Bool) : Fold.seen (entry x) e f=observed x e f := by
  rw [Fold.seen,middle,Fold.sum,Link.wrote,adjusted,Saved.adjusted]
  rfl

theorem resume (x : Row) (e f : Bool) :
    Fold.after (entry x) e f=localRow (changed x e f) 128 422 := by
  rw [Fold.after,middle,travel]
  rfl

theorem low_one (x : Row) (j : Int) : low x true j≠run x 639 j ↔ j= -295 :=
  Recurrent.toggle_one _ _ _

theorem high_one (x : Row) (j : Int) : high x true j≠run x 143 j ↔ j= -361 :=
  Recurrent.toggle_one _ _ _

theorem normal (x : Row) : changed x false false=run x 782 := by
  change run (run x 639) 143=_
  rw [←run_add]

theorem raw (x : Row) : observed x false false=write x := by rw [observed,normal];rfl

theorem home (z : Row) :
    Five.Guarded.after (frame (localRow z 128 422) 4)
      (455+Quad.time 602) (611+Quad.cells 602)=run z 7463 := by
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame]
  unfold frame
  rw [translate,←run_add]
  unfold localRow
  rw [translate,←run_add]
  refine congr (congrArg (run z) ?_) ?_ <;> simp only [Quad.time,Quad.cells] <;> omega

structure Ready (x : Row) (u : Fold) (y : Row) (v : Bits) : Prop where
  lower : Down x ((loop u).make y)
  state : Mode x (phase v)

variable {x y : Row} {u : Fold} {v : Bits}

theorem Ready.live (h : Ready x u y v) :
    u.Active (entry x) (Control.Dense.load stop.tape (supply 602 y)) v := by
  have a := Loop.released (p:=loop u) h.lower h.state
  rw [drift] at a
  have b := (Five.Device.Live.split (d:=start) (e:=u.device.seq stop) a).2
  rw [enter] at b
  exact (Five.Device.Live.split b).1

theorem Ready.trace (h : Ready x u y v) (e f : Bool) :
    sample x=v ∧ observed x e f=u.update v e f := by
  have a := h.live.trace e f
  rw [←seen]
  exact ⟨a.1,a.2.2.2.2⟩

theorem Ready.wires (h : Ready x u y v) (e : Bool) :
    (!(run x 637 (-297)))=u.digit ∧
    run (low x e) 128 (-354)=u.carry v ∧
    run (low x e) 128 (-349)=(!(low x e (-295))) ∧
    run (low x e) 141 (-363)=u.invert := by
  obtain ⟨_,a,b,c,_⟩ := h.live.trace e false
  rw [Fold.literal,early] at a
  unfold localRow at a
  rw [translate,←run_add] at a
  rw [middle,Fold.sum,adjusted] at b
  rw [middle,Link.input] at c
  unfold localRow at c
  rw [translate,←run_add] at c
  exact ⟨a,(Bits.mk.inj b).1,(Bits.mk.inj b).2,c⟩

theorem Ready.changed (h : Ready x u y v) (e f : Bool) :
    let z := run (Adder.changed x e f) 7463
    Down z y ∧ Mode z (phase (observed x e f)) := by
  have a := stop.run (h.live.retained e f)
  rw [leave,seen,resume,show stop.tape.length=4 by rfl] at a
  have r := Pent.send (q:=phase (observed x e f)) (d:=602) (y:=y) a
  dsimp only at r
  rwa [home] at r

theorem Ready.send (h : Ready x u y v) :
    sample x=v ∧ write x=u.next v ∧ Down (run x 8245) y ∧ Mode (run x 8245) (phase (write x)) := by
  have a := h.trace false false
  have b := h.changed false false
  rw [raw] at a
  dsimp only at b
  rw [raw,normal,←run_add] at b
  exact ⟨a.1,a.2,b⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved.Adder
