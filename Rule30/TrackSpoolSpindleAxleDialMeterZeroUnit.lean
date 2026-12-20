import Rule30.TrackSpoolSpindleAxleDialMeterZeroRun
import Rule30.TrackSpoolSpindleAxleDialMeterCount

/-!
One serial unit starts on the generated q0/q1 controller, processes its
own Boolean operands and signed delays, then emits another q0/q1 with a
fresh western continuation. The output date does not depend on any bit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
open Ruler (frame)
open Packet (Has trit)
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500

def Ready (x : Row) (j : Int) (b : Bool) := Has x j 16 (trit.state (key b))
def slot (j : Int) (w : ListOf) := j-↑(3296*w.length+346:Nat)
def next (j : Int) (w : ListOf) := slot j w-50
def ticks (w : ListOf) := 2184*w.length+228
def duration (w : ListOf) := ticks w+24
def result (w : ListOf) (b : Bool) := decide (count w b=0) && value w b
def stock (j : Int) (w : ListOf) := initial j (Meter.cap (plan w))
def plant (j : Int) (w : ListOf) (y : Row) :=
  board (stock j w) y (slot j w) (ticks w)

variable {j : Int} {x y : Row} {b : Bool} {w : ListOf}

theorem finalScore (w : ListOf) (b : Bool) :
    cells (plan w)=3296*w.length+346 ∧
    finish (plan w) (key b)=Ruler.pulse (!(value w b)) ∧
    (time (plan w) (key b):Int)=↑(ticks w)+12*count w b := by
  have h := terminal w 0 b
  unfold arrive total stop address Meter.base at h
  unfold ticks
  exact ⟨by omega,h.2.1,by omega⟩

theorem endSeam {p : Program} (s : Tape x j (Meter.cap p)) :
    Border x (j-↑(cells p)) := by
  have c : Has x (j-↑(cells p)-326) 326 (Weighted.code 0) := (cut p s).1
  intro i l
  have e := c (302+i) (by omega)
  have z : (Weighted.code 0).testBit (302+i)=(Weighted.seam 0).testBit i := by
    have q : ∀i : Fin 24,(Weighted.code 0).testBit (302+i.val)=(Weighted.seam 0).testBit i.val :=
      by decide +kernel
    exact q ⟨i,l⟩
  rw [z,show j-↑(cells p)-326+↑(302+i:Nat)=j-↑(cells p)-24+↑i by omega] at e
  exact e

theorem transit (s : Start x j (key b) (Meter.cap (plan w))) :
    Input x (slot j w) (time (plan w) (key b)) (value w b) := by
  have v := Start.skip (plan w) s
  obtain ⟨l,u,_⟩ := finalScore w b
  rw [u] at v
  unfold slot
  rw [←l]
  exact ⟨whole (plan w) s,endSeam s.tape,v.reg⟩

theorem live (u : Ready x j b) (p : Below x (plant j w y) j) :
    Pending x (slot j w) (time (plan w) (key b)) (value w b) := by
  let z : Row := fun i=>if i<j then stock j w i else x i
  have s : Start z j (key b) (Meter.cap (plan w)) := by
    refine ⟨(Dial.stockReady _ _).copy (fun _ l=>if_pos l),?_⟩
    intro i l
    rw [show z (j+↑i)=x (j+↑i) from if_neg (by omega)]
    exact u _ l
  apply (pending (transit s)).east
  intro i l
  unfold z
  split
  · rename_i h
    rw [p i h,plant,board,if_neg (by omega)]
  rfl

theorem step (u : Ready x j b) (p : Below x (plant j w y) j) (d : 0≤count w b) :
    let z := frame x (duration w)
    Ready z (next j w) (result w b) ∧ Below z y (next j w) ∧
      z (next j w+8)=result w b ∧
      (2≤count w b → Pending z (slot j w) (12*((count w b).toNat-2)) (value w b)) := by
  have c := live u p
  have a := (finalScore w b).2.2
  rw [show time (plan w) (key b)=ticks w+12*(count w b).toNat by omega] at c
  have e : 12∣ticks w := by unfold ticks;omega
  have v := issue c e (y:=y) (by
    intro i l
    rw [p _ (by unfold slot at l;omega),plant,board,if_pos l])
  rw [show bit (count w b).toNat (value w b)=result w b by
    simp only [bit,result,show ((count w b).toNat=0)=(count w b=0) by apply propext;omega]] at v
  refine ⟨v.2,v.1,?_,?_⟩
  · rw [next,show slot j w-50+8=slot j w-42 by omega]
    exact pin v.2
  intro l
  rw [show ticks w+12*(count w b).toNat=duration w+12*((count w b).toNat-2) by
    unfold duration;omega] at c
  exact c.wait (by unfold duration;omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Zero
