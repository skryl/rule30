import Rule30.DoubleTapePentFrontReturn
import Rule30.TwoFiveLibrary

/-!
Programming by blank separation alone. Every pending digit is high
and the command words of each sender and reader are fixed. The nine
keys of the five-state transformation library have implementations
with the same contribution to the full return time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front.Geometry
open Two.Feedback
set_option Elab.async false

def cell (n : Nat) (r : Offset) : Cell := ⟨n,r,true⟩

def ofGaps (n : Nat) : List Offset → Program
  | [] => []
  | r::rs => cell n r::rs.map (cell 0)

def standard (ps : Program) := ∀ p∈ps, p.digit=true

theorem fixed (n : Nat) (rs : List Offset) : standard (ofGaps n rs) := by
  cases rs with
  | nil => simp [standard,ofGaps]
  | cons r rs =>
    intro p h
    rcases List.mem_cons.mp h with rfl|v
    · rfl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    rfl

/-- Each three-cell group takes the same time and uses the same width. -/
def triple (n : Nat) (r : Offset) := ofGaps n [r,0,2-r]

theorem triple_shape (n : Nat) (r : Offset) :
    ticks (triple n r)=212+4*n ∧ cells (triple n r)=316+8*n ∧
    cost (triple n r)=1252+44*n := by
  have e : ∀ j : Offset, j.val+(2-j).val=2 := by decide
  simp only [triple,ofGaps,List.map_cons,List.map_nil,cost,ticks,cells,drift,cell,
    Cell.cells,Cell.ticks,Cell.drift,Cell.gap,distance,initial]
  have := e r
  omega

def gate (r : Offset) (s : State) : State :=
  [[1,3,0,2,4],[3,0,3,4,2],[0,3,4,2,1]][r.val]![s.val]!

theorem gate_eq (n : Nat) (r : Offset) (s : State) :
    eval (triple n r) s=gate r s := by
  change act (2-r) true (act 0 true (act r true s))=gate r s
  decide +revert +kernel

def word (k : Five.Maps.Key) : List Offset := [
  [0,0,0,0,0,0,0,2,0,0,2,0,0,2,0,2,0],
  [0,0,0,0,0,0,0,0,0,0,0,2,0,2,2,0,2],
  [0,0,0,2,2,2],
  [0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,0],
  [0,0,0,0,0,0,0,2,2,1,2,0,0,0,1,0,0],
  [0,0,0,0,0,1,0,0,0,2,1,0,0,0,2,2,0],
  [0,0,0,0,0,0,1,0,1,0,2,0,2,0,0,0,2],
  [0,0,0,0,2,0,0,2,0,0,1,2,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,2]][k.val]!

def extra (k : Five.Maps.Key) := [0,0,103,1,0,0,0,0,1][k.val]!
def key (k : Five.Maps.Key) := ofGaps (extra k) (word k)

set_option maxHeartbeats 2000000 in
theorem key_ok (k : Five.Maps.Key) (s : State) :
    eval (key k) s=Five.Maps.applyKey k s := by decide +revert +kernel

theorem key_cost (k : Five.Maps.Key) : cost (key k)=7058 := by decide +revert +kernel

def program (u : Five.Maps.Program) : Program := u.flatMap key

theorem program_fixed (u : Five.Maps.Program) : standard (program u) := by
  intro p h
  obtain ⟨k,_,e⟩ := List.mem_flatMap.mp h
  exact fixed (extra k) (word k) p e

theorem program_ok (u : Five.Maps.Program) (s : State) :
    eval (program u) s=Five.Maps.eval u s := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih =>
    change eval (key k++program u) s=_
    rw [eval_append,key_ok,ih,Five.Maps.eval]

theorem program_cost (u : Five.Maps.Program) :
    cost (program u)=7058*u.length := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    change cost (key k++program u)=_
    rw [cost_append,key_cost,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def compile (f : State → State) : Program :=
  program (Five.Maps.compile (fun s => encode (f (label s))))

theorem constant (f : State → State) : standard (compile f) := program_fixed _

theorem action (f : State → State) (q : State) : next (compile f) q=f q := by
  rw [next,compile,program_ok,Five.Maps.compiler,unlabel,decode_encode]

theorem time (f : State → State) : period (compile f)=41126 := by
  rw [period,compile,program_cost,Five.Maps.width]

theorem transfer {x y : Row} {q : State} (f : State → State)
    (l : Down x (make (compile f) y)) (h : Mode x q) :
    Down (run x 41126) y ∧ Mode (run x 41126) (f q) := by
  have e := send (ps:=compile f) l h
  rwa [time,action] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front.Geometry
