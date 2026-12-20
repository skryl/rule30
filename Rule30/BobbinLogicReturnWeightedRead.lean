import Rule30.BobbinLogicReturnWeightedSource
import Rule30.BobbinLogicTailTrioEnd

/-! The central register decides the next instruction on this same
orbit. A nineteen-sweep adapter turns every stored zero into one
three-way unit. Its length is independent of the computed number. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false

def route := 2::Tail.Trio.grow
def receive (c : Tape) := Drift.convert route (Tail.Trio.grow++[0]) c

theorem convert (n : Nat) (c : Tape) :
    turns ⟨2,mid [] 0 n (receive c)⟩ 19=Tail.Trio.board c n := by
  have a : Sends [2] [0] [2] [2] := ⟨rfl,rfl⟩
  have b : Sends route [0] route Tail.Trio.unit := a.thenRun Tail.Trio.transfer
  have e : Sends route (Reel.ticks 0 n) route (Action.rep Tail.Trio.unit n) := Scale.copies b n
  have h := e.join (Drift.realizes route (Tail.Trio.grow++[0]) c rfl)
  have k := Scale.closes (a:=Reel.ticks 0 n++receive c) (i:=route) (p:=2) (q:=0)
    (by unfold receive;rw [h.1];rfl)
  exact k.trans (congrArg (fun u => State.mk 0 u) h.2)

def sourceTape (x : Word) (y : Data) (n : Nat) (c : Tape) :=
  raw x y [] n (receive c) 2

def readyAt (x : Word) (y : Data) := delay x (keys y)+1+19

variable {x : Word} {y : Data} (n : Nat)

theorem readCount (h : x=keys y) (c : Tape) :
    turns (scan 0 (sourceTape x y n c)) (readyAt x y)=Tail.Trio.board c (n+cost y) := by
  rw [sourceTape,install,readyAt,turns.add,deliver h,convert]

theorem instruction (h : x=keys y) (d : Tail.Trio.Branch.Code)
    (f : Tail.Trio.Site → Tape) (i : Tail.Trio.Site) (r : Nat)
    (e : n+cost y=5*r+Tail.Trio.digit i) :
    let w := sourceTape x y n (Tail.Trio.Branch.install d f)
    read w (stamp w (readyAt x y+Tail.Trio.Branch.duration d))=
      Tail.Trio.board (f i) (Tail.Trio.Branch.eval (d i) r) := by
  dsimp only
  rw [Fifo.exact,turns.add,readCount n h,e,Tail.Trio.Branch.run (Tail.Trio.Branch.prepared d f)]

def erase : Tail.Trio.Branch.Code := fun _ => none
def target (f : Tail.Trio.Site → Word) (i : Tail.Trio.Site) :=
  let s := scan 0 (f i)
  last s.write s.ones

def choose (x : Word) (y : Data) (n : Nat) (f : Tail.Trio.Site → Word) :=
  sourceTape x y n (Tail.Trio.Branch.install erase (target f))

def selectedAt (x : Word) (y : Data) := readyAt x y+Tail.Trio.Branch.duration erase+1

theorem chooseState (h : x=keys y) (f : Tail.Trio.Site → Word) (i : Tail.Trio.Site) (r : Nat)
    (e : n+cost y=5*r+Tail.Trio.digit i) :
    let w := choose x y n f
    read w (stamp w (selectedAt x y))=scan 0 (f i) := by
  dsimp only
  rw [Fifo.exact,selectedAt,turns,←Fifo.exact,choose,instruction n h erase (target f) i r e]
  change send 0 (last (scan 0 (f i)).write (scan 0 (f i)).ones)=_
  rw [last,send.append,Compare.generate]
  let s := scan 0 (f i)
  have g := (show ∀q : Digit,send 0 (List.replicate q.val 3)=⟨q,[]⟩ by decide +kernel) s.write
  change pre s.ones (send 0 (List.replicate s.write.val 3))=s
  rw [g]
  simp [pre]

theorem chooseRaw (h : x=keys y) (f : Tail.Trio.Site → Word) (i : Tail.Trio.Site) (r : Nat)
    (e : n+cost y=5*r+Tail.Trio.digit i) :
    let w := choose x y n f
    Compare.together w (f i) (stamp w (selectedAt x y+1)) (stamp (f i) 1) := by
  dsimp only
  apply Compare.meet (j:=0)
  exact chooseState n h f i r e

theorem chooseHalt (x : Word) (y : Data) (f : Tail.Trio.Site → Word) (i : Tail.Trio.Site) (r : Nat)
    (e : n+cost y=5*r+Tail.Trio.digit i) :
    (∃t,line source (choose x y n f) t=[]) ↔ x=keys y ∧ ∃t,line source (f i) t=[] := by
  rw [Fifo.halt,Fifo.halt]
  by_cases h : x=keys y
  · have g := chooseState n h f i r e
    dsimp only at g
    rw [Depth.drop _ (selectedAt x y),←Fifo.exact,g]
    exact ⟨fun z => ⟨h,z⟩,fun z => z.2⟩
  rw [choose,sourceTape,install]
  exact iff_of_false (locked _ _ _ _ h) (fun g => h g.1)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
