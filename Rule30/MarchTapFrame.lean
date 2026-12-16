import Rule30.MarchLogResult

namespace Rule30.MovingReel.March.Tap
open Sand (Difference)
open Log (Tape Diff)
open Toggle (Plan Ready skip frame edge)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {x y z : Row} {a b d e : Bool} {u : Duo.Instruction} {i j k n : Nat}
variable {p : Plan} {h g : Tape} {r s : Int}

/-!
Track single-site command assignments in the physical register.
The control experiment fixes the entire initial row including
both operands, the program and any unused eastern sites.
-/
def ask (z : Row) (u : Duo.Instruction) := Toggle.operating (Duo.next z u)
def act (z : Row) (u : Duo.Instruction) (d : Bool) := station (Switch.set (ask z u) d) 5
def drive (z : Row) (p : Plan) (h : Tape) : Nat → Row
  | 0 => frame z p 0
  | k+1 => act (drive z p h k) (p k) (h k)

def raw (z : Row) (p : Plan) : Tape := fun i=>Toggle.arm p i z

theorem equal (w : ∀i<k,h i=g i) (z : Row) (p : Plan) :
    drive z p h k=drive z p g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [drive,drive,ih (fun i l=>w i (by omega)),w k (by omega)]

theorem same (z : Row) : Switch.set z (z (-1))=z := by
  funext j
  rw [Switch.set];split
  · subst j;rfl
  rfl

theorem natural (z : Row) (p : Plan) (k : Nat) :
    drive z p (raw z p) k=frame z p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [drive,ih,act,ask,raw,Toggle.arm,same,Toggle.finish,Toggle.stepFrame]

theorem arrive (z : Row) (u : Duo.Instruction) :
    ask z u=view (run z (618+52*u.delay)) (-278-26*↑u.delay) := by
  funext i
  simp only [ask,Toggle.operating,Toggle.sense,Toggle.strip,Duo.next,station,
    view_run,view,←run_add]
  rw [show Duo.time u+(26*8+2)=618+52*u.delay by unfold Duo.time;omega]
  congr 1;unfold Duo.distance position;omega

theorem mark (z : Row) (p : Plan) (k : Nat) :
    raw z p k=run z (Toggle.elapsed p k+618+52*(p k).delay)
      (-(Toggle.shift p k:Int)-279-26*↑(p k).delay) := by
  change ask (frame z p k) (p k) (-1)=_
  rw [arrive,frame,view_run,view,view,←run_add,Nat.add_assoc]
  congr 1;omega

theorem moved (w : Difference x y r) (t : Nat) (s : Int) :
    Difference (view (run x t) s) (view (run y t) s) (r+t-s) := by
  have e := w.move t
  constructor
  · rw [view,view,show s+(r+↑t-s)=r+↑t by omega];exact e.1
  intro j l
  exact e.2 _ (by omega)

end Rule30.MovingReel.March.Tap
