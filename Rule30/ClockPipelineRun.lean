import Rule30.ClockPipelineGate

/-!
Serial composition. The table of ready times depends only on the
program. On the running row each result cell is the sole input
carried into the following stage.
-/
namespace Rule30.ClockPipeline
open Ruler (frame)
open HiddenTile (Strip)
open Quad.Glider.Courier (Below)

abbrev Program := List Stage

def address : Program → Int
  | [] => 0
  | c::cs => c.pin (address cs)

def duration : Program → Nat
  | [] => 0
  | c::cs => c.ticks+duration cs

def output : Program → Bool → Bool
  | [], b => b
  | c::cs, b => output cs (c.answer b)

def Valid : Program → Bool → Prop
  | [], _ => True
  | c::cs, b => c.Valid b ∧ Valid cs (c.answer b)

def board : Program → Row
  | [] => Forward.seed (Forward.finite []) false
  | c::cs => c.plant (address cs) (fun _ => false) (board cs)

def prepared (cs : Program) (b : Bool) : Row := fun i =>
  if i<address cs then board cs i else (Forward.state b).testBit (i-address cs).toNat

structure Ready (x : Row) (cs : Program) (b : Bool) : Prop where
  common : Below x (board cs) (address cs)
  token : Strip x (address cs) 4 (Forward.state b)

variable {x : Row} {b : Bool} {cs : Program} {c : Stage}

theorem initialized (cs : Program) (b : Bool) : Ready (prepared cs b) cs b := by
  constructor
  · intro i hi;rw [prepared,if_pos hi]
  intro i _
  rw [prepared,if_neg (by omega),show (address cs+↑i-address cs).toNat=i by omega]

theorem Ready.pin (h : Ready x cs b) : x (address cs) = b := by
  have q := h.token 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  cases b <;> exact q

theorem Ready.enter (h : Ready x (c::cs) b) :
    c.plant (address cs) x (board cs)=x := by
  funext i
  by_cases l : i<address (c::cs)
  · rw [h.common _ l]
    exact c.common _ _ _ _ i l
  exact c.high _ _ _ i (by rw [address] at l;omega)

theorem Ready.next (h : Ready x (c::cs) b) (v : c.Valid b) :
    Ready (frame x c.ticks) cs (c.answer b) := by
  have p : x (c.pin (address cs))=b := h.pin
  have z := Stage.deliver p v (board cs)
  rw [h.enter] at z
  exact ⟨z.2,z.1⟩

theorem Ready.finish (h : Ready x cs b) (v : Valid cs b) :
    Ready (frame x (duration cs)) [] (output cs b) := by
  induction cs generalizing x b with
  | nil => rw [duration,Ruler.origin];exact h
  | cons c cs ih =>
    rw [duration,output,Ruler.add]
    exact ih (h.next v.1) v.2

theorem Ready.train (h : Ready x [] b) : ClockAlarm.Train x 0 b := by
  constructor
  · exact fun i hi => (h.token i hi).symm
  intro k i hi
  have a := (Forward.initialized (Forward.finite []) false).tape k i hi
  have q : Forward.compile (Forward.finite []) k = (2:Forward.Op) := by
    rw [Forward.compile,Forward.finite,List.getElem?_eq_none (by simp)]
    rfl
  change i<456 at hi
  have l : Forward.reader.start 0 k+↑i<address [] := by
    rw [Packet.Machine.start,address,show Forward.reader.width=456 by rfl];omega
  rw [h.common _ l]
  rw [q] at a
  exact a

end Rule30.ClockPipeline
