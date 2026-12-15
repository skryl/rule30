import Rule30.TwoFiveSaveCounter
import Rule30.DoubleTapePentReportCode
import Rule30.DoubleTapePentPeriod

/-!
A persistent quaternary register. Both digit writes return to the
same station and then both are reused on the next operation.
A complete round, including the return, uses 7880 ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved
open Two.Feedback
open Five.Save (Op Bits Link adjust)
open Recurrent (frame translate)
set_option Elab.async false

def phase (v : Bits) : State := if v.lo then (if v.hi then 4 else 2) else (if v.hi then 1 else 0)
def start := Five.Device.keys [3]
def stop := Five.Device.keys [1,1]
def loop (u : Op) : Loop := ⟨start.seq (u.issued.seq stop)⟩
def entry (x : Row) := frame (port x 41) 2
def sample (x : Row) := Five.Save.bits (entry x)
def write (x : Row) : Bits := ⟨run x 574 (-265),run x 717 (-331)⟩

theorem phase_zero (v : Bits) : phase v=0 ↔ v.value=0 := by
  rcases v with ⟨a,b⟩
  decide +revert +kernel

theorem enter (v : Bits) : start.action (label (phase v))=v.code := by
  rcases v with ⟨a,b⟩
  decide +revert +kernel

theorem leave (v : Bits) : stop.action v.code=encode (phase v) := by
  rcases v with ⟨a,b⟩
  decide +revert +kernel

theorem period (u : Op) : (loop u).period=7880 := by
  change 5836+73*(start.seq (u.issued.seq stop)).cost=7880
  rw [Five.Device.cost_seq,Five.Device.cost_seq,Op.cost]
  rfl

theorem drift (u : Op) : (loop u).drift=572 := by
  change 404+6*(start.seq (u.issued.seq stop)).cost=572
  rw [Five.Device.cost_seq,Five.Device.cost_seq,Op.cost]
  rfl

theorem action (u : Op) (v : Bits) : (loop u).next (phase v)=phase (u.next v) := by
  change decode ((start.seq (u.issued.seq stop)).action (label (phase v)))=_
  rw [Five.Device.apply_seq,enter,Five.Device.apply_seq,Op.action,leave,decode_encode]

def localRow (x : Row) (n : Nat) (a : Int) : Row := fun j => run x n (j-a)
def stage (x : Row) (n : Nat) (a : Int) (e : Bool) := adjust (run x (n+15)) (-5-a) e

theorem early (x : Row) : entry x=localRow x 559 260 := by
  funext j
  rw [entry,port,Three.Cards.port,←Recurrent.frame_add,frame,
    show shift x (-2)=(fun i => x (i-2)) by rfl,translate,localRow]
  congr 1;omega

theorem adjusted (x : Row) (n : Nat) (a : Int) (e : Bool) :
    adjust (run (localRow x n a) 15) (-5) e=fun i => stage x n a e (i-a) := by
  funext j
  unfold localRow
  cases e <;> simp only [stage,adjust,if_true,Bool.false_eq_true,if_false,Recurrent.toggle,
    translate,←run_add,show (j-a= -5-a)=(j= -5) by apply propext;omega]

theorem travel (x : Row) (n : Nat) (a : Int) (e : Bool) :
    Link.after (localRow x n a) e=localRow (stage x n a e) 128 (a+66) := by
  funext j
  rw [Link.after,Five.Save.settle,adjusted,translate,localRow]
  congr 1;omega

def low (x : Row) (e : Bool) := stage x 559 260 e
def high (z : Row) (f : Bool) := stage z 128 326 f
def changed (x : Row) (e f : Bool) := high (low x e) f
def observed (x : Row) (e f : Bool) : Bits := ⟨low x e (-265),changed x e f (-331)⟩

theorem seen (x : Row) (e f : Bool) : Op.seen (entry x) e f=observed x e f := by
  rw [Op.seen,early,travel,Link.wrote,Link.wrote,adjusted,adjusted]
  rfl

theorem resume (x : Row) (e f : Bool) :
    Op.after (entry x) e f=localRow (changed x e f) 128 392 := by
  rw [Op.after,early,travel,travel]
  rfl

theorem low_one (x : Row) (j : Int) : low x true j≠run x 574 j ↔ j= -265 :=
  Recurrent.toggle_one _ _ _

theorem high_one (x : Row) (j : Int) : high x true j≠run x 143 j ↔ j= -331 :=
  Recurrent.toggle_one _ _ _

theorem normal (x : Row) : changed x false false=run x 717 := by
  change run (run x 574) 143=_
  rw [←run_add]

theorem raw (x : Row) : observed x false false=write x := by rw [observed,normal];rfl

theorem home (z : Row) :
    Five.Guarded.after (frame (localRow z 128 392) 4)
      (455+Quad.time 572) (611+Quad.cells 572)=run z 7163 := by
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame]
  unfold frame
  rw [translate,←run_add]
  unfold localRow
  rw [translate,←run_add]
  refine congr (congrArg (run z) ?_) ?_ <;> simp only [Quad.time,Quad.cells] <;> omega

structure Ready (x : Row) (u : Op) (y : Row) (v : Bits) : Prop where
  lower : Down x ((loop u).make y)
  state : Mode x (phase v)

variable {x y : Row} {u : Op} {v : Bits}

theorem Ready.live (h : Ready x u y v) :
    u.Active (entry x) (Control.Dense.load stop.tape (supply 572 y)) v := by
  have a := Loop.released (p:=loop u) h.lower h.state
  rw [drift] at a
  have b := (Five.Device.Live.split (d:=start) (e:=u.issued.seq stop) a).2
  rw [enter] at b
  exact (Five.Device.Live.split b).1

theorem Ready.trace (h : Ready x u y v) (e f : Bool) :
    sample x=v ∧ observed x e f=u.write v e f := by
  have a := h.live.trace e f
  rw [←seen]
  exact ⟨a.1,a.2.2.2.2⟩

theorem Ready.changed (h : Ready x u y v) (e f : Bool) :
    let z := run (Saved.changed x e f) 7163
    Down z y ∧ Mode z (phase (observed x e f)) := by
  have a := stop.run (h.live.retained e f)
  rw [leave,seen,resume,show stop.tape.length=4 by rfl] at a
  have r := Pent.send (q:=phase (observed x e f)) (d:=572) (y:=y) a
  dsimp only at r
  rwa [home] at r

theorem Ready.force (h : Ready x u y v) (b : Bits) :
    ∃ e f : Bool, observed x e f=b ∧ Down (run (Saved.changed x e f) 7163) y ∧
      Mode (run (Saved.changed x e f) 7163) (phase b) := by
  obtain ⟨e,f,a,_⟩ := h.live.replay b
  rw [seen] at a
  exact ⟨e,f,a,by rw [←a];exact h.changed _ _⟩

theorem Ready.send (h : Ready x u y v) :
    sample x=v ∧ write x=u.next v ∧ Down (run x 7880) y ∧ Mode (run x 7880) (phase (write x)) := by
  have a := h.trace false false
  have b := h.changed false false
  rw [raw] at a
  dsimp only at b
  rw [raw,normal,←run_add] at b
  exact ⟨a.1,a.2,b⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Saved
