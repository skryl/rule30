import Rule30.LampStopCarrier29RimQuarterDuetBridge

/-! The common prehistory exposes the 199 rays at age eight. The actual
pair high drives the outgoing sign. The same conclusion holds after a single
diagnostic inversion, with complementary sign and the same western payload. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (West)

def receiver (s : RingScan.Tape) := Rearm.prep plate 199 lead s

/-- With edit false this is definitionally the original row. -/
def change (x : Row) (n : Nat) (edit : Bool) : Row :=
  if edit then fun i => if i= -↑(n+10:Nat) then !(x i) else x i else x

def moment (d : Bool) (j : Nat) := date d j+8

variable {x : Row} {n p j k : Nat} {s : RingScan.Tape} {d live edit : Bool}

theorem keep (x : Row) (n : Nat) (edit : Bool) :
    Keep (change x n edit) x n := by
  intro i h
  cases edit
  · rfl
  rw [change,if_pos rfl,if_neg (by omega)]

theorem west (x : Row) (n : Nat) (edit : Bool) :
    West (change x n edit) (n+11)=West x (n+11) := by
  cases edit
  · rfl
  funext i
  change change x n true (-↑(n+11+i:Nat))=x _
  rw [change,if_pos rfl,if_neg (by omega)]

theorem current (a : Data x n p) (edit : Bool) :
    Data (change x n edit) n (altered p edit) := by
  intro i hi
  cases edit
  · simpa [change,altered] using a i hi
  rw [change,if_pos rfl,altered,if_pos rfl,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases z : i=10
  · subst i
    rw [if_pos rfl,a _ hi,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),a _ hi,decide_eq_false (by omega : 10≠i),Bool.xor_false]

theorem drives (a : At x n 136 (Sensor.state false))
    (h : Shows x n (incoming live)) (edit : Bool) :
    Shows (change (frame x 8) n edit) (n+11) (source live edit) := by
  have l : 8≤(incoming live).length := by cases live <;> decide
  have f : Shows (frame x 8) n ((incoming live).drop 8) := by
    intro i u
    rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact h (8+i) (by rw [List.length_drop] at u;omega)
  exact traffic (current (Data.until a h l) edit) ((keep _ _ edit).shows f)

theorem stream (a : Report x n d k) (l : 4*j≤lag d k)
    (e : lag d k=4*j → lowBit d k=true) :
    Shows (frame x (date d j)) n (incoming (Sensor.running d k j)) := by
  have f := Sensor.test a l
  unfold incoming
  by_cases z : 4*j<lag d k
  · rw [Sensor.running,decide_eq_true z] at f ⊢
    exact f
  rw [e (by omega),show Sensor.gate (odd k) true (Sensor.running d k j)=
    Sensor.gate false true (Sensor.running d k j) by cases odd k <;> rfl] at f
  exact f

theorem receive (m : 2≤n) (h : Shows x (n+11) (source live edit))
    (w : West x (n+11)=receiver s) :
    Pair.Signal (frame x 148) (n+210) 0 0 (some (live ^^ edit)) ∧
    West (frame x 148) (n+210)=s := by
  obtain ⟨u,v⟩ := Rearm.section_run (s:=s) (by omega) h w (route live edit)
  rw [show lead.length=148 by simp [lead,Rearm.carrier]] at u v
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact u⟩,v⟩

/-- Any installed round works. Only if the count is exhausted on that
round do we require the C terminal. Neither the common prefix nor the
western preparation uses the count, the halt test or any later operands. -/
theorem transfer (m : 2≤n) (a : Report x n d k)
    (y : West x n=Sensor.install false d j (receiver s))
    (l : 4*j≤lag d k) (e : lag d k=4*j → lowBit d k=true) :
    let z := frame x (moment d j)
    z (-↑(n+10:Nat))=Sensor.running d k j ∧
    ∀edit, let r := frame (change z n edit) 148
           Pair.Signal r (n+210) 0 0 (some (Sensor.running d k j ^^ edit)) ∧
           West r (n+210)=s := by
  have f := progress a (Sensor.prepared a m y).1 l
  rw [Sensor.returnSeed] at f
  obtain ⟨w,p⟩ := Sensor.relay a m y l (by intro h;contradiction)
  simp only [Sensor.active,Sensor.answer,Bool.false_eq_true,if_false,Bool.not_not] at p
  refine ⟨p,fun edit => ?_⟩
  have g := drives f (stream a l e) edit
  rw [←Ruler.add] at g
  exact receive m g ((west _ _ edit).trans w)

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
