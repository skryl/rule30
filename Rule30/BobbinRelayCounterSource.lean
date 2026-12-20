import Rule30.BobbinRelayCounterTrace
import Rule30.BobbinLogicReturnProgram

/-!
The physical path supplies the before and after configurations of
each bounded CM2 step. At the original five-rule FIFO checkpoints
these give the exact bank contents. This relates compiled stages,
not physical realizations of each of the intervening FIFO commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Path history beginAt)
open Two.Ray (Table State)
open HiddenTile.Holly.Home
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable {m j h : Nat} {a z : List (Path m)} {w : Path m}

def recover (s : State m) (w : Path m) : State m :=
  let r := finish (beginAt s.pc) w
  ⟨r.pc,(s.x+r.dx).toNat,(s.y+r.dy).toNat⟩
def tape (p : Table m) (s : State m) (h : Nat) := Fifo.Return.Stack.input p h s
def checkpoint (p : Table m) (s : State m) (h j : Nat) :=
  let u := tape p s h
  Fifo.read u (Fifo.stamp u (50*j))
def contents (p : Table m) (s : State m) (d : Nat) :=
  Fifo.Return.Stack.encode (Fifo.Return.Stack.program p d) s
def exhausted (p : Table m) (s : State m) (h : Nat) :=
  ∃t,line source (tape p s h) t=[]

theorem recovered (p : Table m) (s : State m) (j : Nat) :
    recover s (history p s j)=iterateSource (Two.step p) s j := by
  have e := position p (s:=s) (a:=beginAt s.pc) (x:=s.x) (y:=s.y)
    (by simp [Paths.Realizes,beginAt]) j
  simp [recover,e.1,e.2.1,e.2.2]

theorem transition (p : Table m) (s : State m) (j : Nat) :
    iterateSource (Two.step p) s (j+1)=Two.step p (iterateSource (Two.step p) s j) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih _

theorem prior (p : Table m) (s : State m) (j : Nat) :
    (history p s (j+1)).take j=history p s j := by
  rw [Reach.Pool.history_append,List.take_append_of_le_length (by simp [Paths.history_length]),
    List.take_of_length_le (by simp [Paths.history_length])]

theorem aligned (p : Table m) (s : State m) (l : j≤h) (e : proposals s.pc j=a++w::z)
    (u : seen (run (board p s h) (visit s.pc j a w))) :
    checkpoint p s h j=contents p (recover s (w.take j)) (h-j) ∧
    Two.step p (recover s (w.take j))=recover s w ∧
    (j<h → checkpoint p s h (j+1)=contents p (recover s w) (h-(j+1))) := by
  rw [(observed p s l e).mp u,prior,recovered,recovered]
  exact ⟨Fifo.Return.Stack.stage p s h j l,(transition p s j).symm,
    fun r => Fifo.Return.Stack.stage p s h (j+1) r⟩

theorem agrees (p : Table m) (s : State m) (h : Nat) :
    (exhausted p s h ↔ detector.eventually (board p s h)) ∧
    (exhausted p s h ↔ ∃t,found (board p s h) t) := by
  have a : exhausted p s h ↔ stopped p (iterateSource (Two.step p) s h) :=
    Fifo.Return.Stack.bounded p s h
  have b := a.trans (bounded p s h).symm
  exact ⟨b,b.trans (exists_congr (fun t => (spatial p s h t).trans (vertical p s h t).symm))⟩

theorem cm2 (p : CM.Table) (s : CM.State) :
    (∃h,detector.eventually (board (CM.program p) (CM.start p s) h)) ↔ CM.Terminates p s := by
  refine Iff.trans ?_ (Fifo.Return.Stack.cm2 p s)
  exact exists_congr (fun h => (agrees (CM.program p) (CM.start p s) h).1.symm)

end Rule30.ForwardLoom.Bobbin.Relay.Counter
