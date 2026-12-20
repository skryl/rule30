import Rule30.BobbinLogicReturnWeightedPop

/-! A computed fold on paired input bits determines the next binary
program. The original count can be any 5r+4. The same erase command
works for every r. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
open HiddenTile.Ivy.Fifo (Word line)
open Tail.Trio (Site)
set_option Elab.async false

def exit (w : Word) := Tail.Trio.Branch.install erase (target fun _ => w)

theorem discard (w : Word) (r : Nat) :
    turns (Tail.Trio.board (exit w) (bias (5*r+4))) 99=scan 0 w := by
  have a : bias (5*r+4)=5*(r+1)+Tail.Trio.digit 2 := by
    change 5*r+4+5=5*(r+1)+4
    omega
  have b : Tail.Trio.Branch.duration erase=98 := by decide +kernel
  rw [a,show 99=98+1 by rfl,turns,←b,exit,Tail.Trio.Branch.run
    (Tail.Trio.Branch.prepared erase (target fun _ => w))]
  change send 0 (last (scan 0 w).write (scan 0 w).ones)=_
  rw [last,send.append,Compare.generate]
  let s := scan 0 w
  have g := (show ∀q : Digit,send 0 (List.replicate q.val 3)=⟨q,[]⟩ by decide +kernel) s.write
  change pre s.ones (send 0 (List.replicate s.write.val 3))=s
  rw [g]
  simp [pre]

variable {σ : Type} (next : σ → Site → σ) (out : σ → Word) (s : σ)
    (r : Nat) {x y : Word}

def controller (k : Nat) := program next (fun p => exit (out p)) k s
def machine (x y : Word) := tape x y (5*r+4) (controller next out s y.length)
def selected (x y : Word) := out (fold next x y s)
def launchAt (x : Word) := elapsed x+99

theorem release (e : x.length=y.length) :
    let w := machine next out s r x y
    read w (stamp w (launchAt x))=scan 0 (selected next out s x y) := by
  have h := recovered next (fun p => exit (out p)) e s (5*r+4)
  dsimp only at h ⊢
  rw [machine,controller,launchAt,Fifo.exact,turns.add,←Fifo.exact,h,discard]
  rfl

theorem launch (e : x.length=y.length) :
    let w := machine next out s r x y
    let v := selected next out s x y
    Compare.together w v (stamp w (launchAt x+1)) (stamp v 1) := by
  dsimp only
  apply Compare.meet (j:=0)
  exact release next out s r e

theorem halts (e : x.length=y.length) :
    (∃t,line source (machine next out s r x y) t=[]) ↔
      ∃t,line source (selected next out s x y) t=[] := by
  have h := release next out s r e
  dsimp only at h
  rw [Fifo.halt,Fifo.halt,Depth.drop _ (launchAt x),←Fifo.exact,h]

theorem duration (x : Word) : launchAt x+1=117*x.length+119 := by
  unfold launchAt elapsed ready
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
