import Rule30.BobbinLogicReturnCyclerTwinStreamAgenda

/-! One literal source input runs an initial stream and then a
list of live tests. After the tests any final template sees the
updated bank. All further measurements use the original clock. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000

def setup (l : Tape) (t : Template) := Template.append (delay l.length t) (agenda 0 l)
def answer (v : Word) (l : Tape) := evolve v (bits v l)
def result (t : Template) (v : Word) (l : Tape) := State.mk 0 (render (answer v l) t)
def input (t : Template) (l : Tape) (v w : Word) := build (setup l t) v w
def time (w : Word) (l : Tape) := 5*w.length+74*l.length

theorem stock (l : Tape) (t : Template) : slots (setup l t)=slots t + 5*l.length := by
  rw [setup,slots,delaySlots,agendaSlots]

theorem dispatch (t : Template) (v : Word) (l : Tape) :
    turns ⟨0,render v (setup l t)⟩ (74*l.length)=result t v l := by
  have h : Sends (trace (bits v l)) (render v (agenda 0 l)) (out (bits v l)) [] :=
    fires v l 0 [] rfl
  have i := (reached _ v _ (bitsLen v l) t).join h
  rw [List.append_nil] at i
  have j : Sends (trace (bits v l)) (render v (setup l t)) (out (bits v l))
      (render (answer v l) t) := i
  have z := Scale.closes (p:=0) (q:=0) (i:=trace (bits v l)) (a:=render v (setup l t))
    (by rw [j.1,rotate])
  rw [traceLen,bitsLen,j.2] at z
  exact z

theorem launch (t : Template) (l : Tape) (v w : Word) :
    turns (scan 0 (input t l v w)) (time w l)=result t (run v w) l := by
  rw [time,input,turns.add,computed,dispatch]

theorem sameSize (t : Template) (l : Tape) (v w z : Word) (h : w.length=z.length) :
    (input t l v w).length=(input t l v z).length := sameWidth _ _ _ _ h

theorem future (t : Template) (l : Tape) (v w : Word) (n : Nat) :
    let x := input t l v w
    Fifo.read x (stamp x (time w l+n))=turns (result t (run v w) l) n := by
  dsimp only
  rw [Fifo.exact,turns.add,launch]

theorem halt (t : Template) (l : Tape) (v w : Word) :
    (∃n,line source (input t l v w) n=[]) ↔ drains (result t (run v w) l) := by
  rw [Fifo.halt,Depth.drop _ (time w l),launch]

theorem handoff (c : Call) (l : Tape) (v w : Word) :
    let x := input (program (code c)) l v w
    Fifo.read x (stamp x (time w l+98))=Parallel.result c (answer (run v w) l) := by
  dsimp only
  rw [future,result,show 98=63+35 from rfl,turns.add,turnOver,delivered]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
