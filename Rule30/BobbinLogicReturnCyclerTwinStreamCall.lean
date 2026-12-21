import Rule30.BobbinLogicReturnCyclerTwinStreamPanel

/-! The total in a newly calculated bank chooses an arbitrary next
state. The state can be prefixed by a recipe using this same bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000

structure Call where
  body : Recipe
  last : Reel.Dial.Menu

def code (c : Call) := Cell.join (setup c.body) (signal c.last)
def result (c : Call) (v : Word) := pre (emit v c.body) (c.last (phase v.length))
def input (c : Call) := rawInput (code c)
def duration (w : Word) := 5*w.length+98

theorem delivered (c : Call) (v : Word) :
    turns ⟨4,material v (code c)⟩ 35=result c v := by
  let y := c.last (phase v.length)
  have j : Sends Reel.Dial.enter (material v (code c)) (Reel.Dial.exit y.write)
      (emit v c.body++y.ones) := (programmed v c.body).join (signalOK c.last v)
  have h := Scale.closes (p:=4) (q:=y.write) (a:=material v (code c))
    (i:=Reel.Dial.enter) (by rw [j.1];rfl)
  rw [j.2] at h
  exact h

theorem computedCall (c : Call) (v w : Word) :
    turns (scan 0 (input c v w)) (duration w)=result c (run v w) := by
  rw [duration,show 5*w.length+98=5*w.length+63+35 by omega,
    turns.add,input,installed,delivered]

theorem future (c : Call) (v w : Word) (n : Nat) :
    let x := input c v w
    read x (stamp x (duration w+n))=turns (result c (run v w)) n := by
  dsimp only
  rw [Fifo.exact,turns.add,computedCall]

theorem empties (c : Call) (v w : Word) :
    (∃n,line source (input c v w) n=[]) ↔ drains (result c (run v w)) := by
  rw [Fifo.halt,Depth.drop _ (duration w),computedCall]

def choose (c : Reel.Dial.Menu) : Call := ⟨.text (fun _ => []),c⟩

theorem five (c : Reel.Dial.Menu) (v w : Word) :
    let x := input (choose c) v w
    read x (stamp x (duration w))=c (phase (run v w).length) := by
  dsimp only
  rw [Fifo.exact,computedCall,result,choose,emit,pre.nil]

def reuse (e : Tape) (f : Digit → Word) : Call :=
  ⟨.copy,fun d => ⟨0,delayed e 0 (f d)⟩⟩

theorem again (e : Tape) (f : Digit → Word) (v w : Word) :
    let u := run v w
    let z := f (phase u.length)
    let x := input (reuse e f) v w
    read x (stamp x (duration w+5*z.length))=⟨0,bank (run u z)++e⟩ := by
  dsimp only
  rw [Fifo.exact,turns.add,computedCall]
  exact (available _ _).finish _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
