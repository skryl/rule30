import Rule30.TrackSpoolSpindleThreadTape

/-!
The 549-site entrance includes a full high command with program [1]
and a synchronizing patch. Its first Forward operation corrects the
complement carried by the accepted high branch. The stock is fixed.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Packet (Has evolve agree)
open Plan.Packed (join)
open Ruler (frame)
open Stride (parse elapsed checkSteps)
open Forward (packet)
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option Elab.async false

def head := 0x71c41ba5eb9b5bc4dbc3b8959f531bcfeb634bff296e8f641045de9961374f7d1b0c708bc54aa8476b95c834dc13720d3720d3704dc13720d3704dc13704dc834dc13704d
def Enter (x : Row) (j : Int) (b : Bool) := Has x j 549 head ∧ X x (j+549) b
def word (b : Bool) := join 1 549 head (letter b)
def high (b : Bool) := evolve (word b) 41
def kept (b : Bool) := if b then 502 else 496
def paths (b : Bool) := parse (if b then "331313333333333" else "333333331133333")
def restarts (b d : Bool) :=
  parse (if b then (if d then "3333133" else "3333313") else (if d then "3333133" else "3313333"))
def resume (b d : Bool) := Forward.Cert.edit (high b) 489 d
def target (d : Bool) := join 1 456 (packet flip) (Forward.state (!d))
def boot (x : Row) (j : Int) (d : Bool) :=
  Slot x j flip ∧ Register x (j+456) (!d)
def edit (x : Row) (j : Int) (d : Bool) := Forward.put (frame x 41) (j+489) d

theorem leads : agree 120 head (packet flip)=true := by decide +kernel

theorem checks : ∀b d : Bool,
    elapsed (paths b)=41 ∧ elapsed (restarts b d)=19 ∧
    checkSteps (high b) (kept b) 557 (word b) (paths b)=true ∧
    (high b).testBit 489=b ∧
    checkSteps (target d) 460 (kept b) (resume b d) (restarts b d)=true := by
  decide +kernel

variable {x : Row} {j : Int} {b : Bool} {n r a : Nat} {ds : List Bool}

theorem Enter.start (h : Enter x j b) : Has x j 557 (word b) := by
  apply h.1.append (n:=549) (m:=8) (b:=letter b)
  intro r l
  exact (h.2 r l).symm

theorem lifted (h : Has x j n a) {z t : Nat} (c : checkSteps z r n a ds=true)
    (l : elapsed ds=t) : Has (frame x t) j r z := by
  have v := Stride.sound h c
  rw [l] at v
  intro u w
  rw [frame,show j+↑u+↑t=j+↑t+↑u by omega]
  exact v u w

theorem Enter.issue (h : Enter x j b) : Has (frame x 41) j (kept b) (high b) :=
  lifted h.start (checks b b).2.2.1 (checks b b).1

theorem Enter.marker (h : Enter x j b) : frame x 41 (j+489)=b :=
  (h.issue 489 (by unfold kept;split <;> decide)).symm.trans (checks b b).2.2.2.1

theorem Enter.switched (h : Enter x j b) (d : Bool) : boot (frame (edit x j d) 19) j d := by
  have u := Forward.Cert.edited h.issue 489 d
  have v := lifted u (checks b d).2.2.2.2 (checks b d).2.1
  exact Has.split (n:=456) (m:=4) (a:=packet flip) (b:=Forward.state (!d)) v

theorem Enter.original (h : Enter x j b) : boot (frame x 60) j b := by
  have e : edit x j b=frame x 41 := by
    funext r
    by_cases d : r=j+489
    · rw [d,edit,Forward.put,if_pos rfl,h.marker]
    rw [edit,Forward.put,if_neg d]
  have q := h.switched b
  rw [e,←Ruler.add] at q
  exact q

end Rule30.TrackSpool.Spindle.Thread
