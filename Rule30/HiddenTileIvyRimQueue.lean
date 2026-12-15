import Rule30.HiddenTileIvyRimDrop

/-! Direct queue semantics for a bounded cyclic tag tape. Each high
state gives the same clock beat. The eastern neighbor distinguishes
a single item from a pair of items on three separate ticks. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older newer)
open Twig (Feed state input Raw)
open Fifo (feed line tape table Word Fits Unary Ended)
open CTS (Program)

def queue (r : Nat → Row) (k : Nat) := tape (cells r k)
def Loaded (x : Row) (p : Program) (w : Word) := Ready x (feed p) (input w)
def Presence (r : Nat → Row) (k : Nat) (b : Bool) :=
  ∀u,u<3 → r (tap k+2*u) 0=true ∧ r (tap k+2*u) 1=b

variable {x : Row} {p : Program} {w : Word} {k : Nat}

theorem installation (p : Program) :
    ∃e : Encoding,pins e ∧ ∀w,Loaded (e.row w) p w := install (Fifo.cyclic p)

theorem Loaded.tape (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    queue (run x) k=line p w k := by
  rw [queue,Ready.stored g,Fifo.stateAt a,a k]

theorem Loaded.raw (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    Raw (inspect x k) ((line p w k).head?.getD false) := by
  rw [←(a k).head,←Fifo.stateAt a]
  exact Ready.raw g k

theorem Loaded.action (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    queue (run x) (k+1)=(queue (run x) k).tail ++
      (if run x (period*k+16075) 1723 then table p k else []) := by
  have e : run x (period*k+16075) 1723=(line p w k).head?.getD false :=
    (position x k).2.symm.trans (g.raw a k).2.2.2.1
  rw [e,g.tape a,g.tape a,Fifo.tick]
  cases line p w k with
  | nil => rfl
  | cons b u => cases b <;> simp [Fifo.takeOne]

theorem Loaded.touch (g : Loaded x p w) (a : Fits p w) {b : Bool}
    (z : line p w k=if b then [true,true] else [true]) :
    Presence (run x) k b := by
  have e : state (feed p) 0 (input w) k=on b := by
    rw [Fifo.stateAt a,z]
    cases b <;> rfl
  exact fun _ u => Ready.touch g e u

theorem Loaded.clock (g : Loaded x p w) (a : Unary p w) (k : Nat) :
    run x (mark k) 0=true ↔ line p w k=[] := by
  rw [Ready.branch g,Fifo.stateAt a.fits]
  rcases a k with e|e|e <;> rw [e] <;> decide

theorem Loaded.iff (g : Loaded x p w) (a : Unary p w) :
    (∃k,run x (mark k) 0=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  exists_congr (g.clock a)

theorem occupied (a : Unary p w) (b : line p w k≠[]) :
    older (state (feed p) 0 (input w) k)=true := by
  rw [Fifo.stateAt a.fits]
  rcases a k with e|e|e
  · contradiction
  · rw [e];rfl
  rw [e];rfl

theorem Loaded.forever (g : Loaded x p w) (a : Unary p w)
    (b : ¬Halts CTS.next CTS.halted (CTS.initial p w)) : Cyclic (run x) 0 (period*p.size) :=
  Ready.forever g (Fifo.cyclic _) (fun j => occupied a (fun e => b ⟨j,e⟩))

theorem Loaded.halts (g : Loaded x p w) (a : Unary p w) (b : Ended p w k) :
    Break (run x) (feed p) k := by
  apply Ready.halts g
  · exact fun j h => occupied a (by rw [ne_eq,b j];omega)
  rw [Fifo.stateAt a.fits,(b k).mpr (by omega)]
  rfl

theorem Loaded.deletion (g : Loaded x p w) (a : Unary p w)
    (b : line p w k=[true,true]) (e : table p k=[]) :
    Break (drop x k) (feed p) (k+1) ∧
    ∀u,queue (drop x k) (k+1+u)=[] := by
  have s : state (feed p) 0 (input w) k=3 := by rw [Fifo.stateAt a.fits,b];rfl
  have d : feed p k 2=0 := by rw [feed,e];rfl
  constructor
  · refine Ready.stop g (fun j h => occupied a ?_) s (by rw [d];rfl)
    intro q
    have z := Fifo.line.done q h
    rw [b] at z
    contradiction
  intro u
  rw [queue,Ready.cellsAfter g s,d]
  have z : state (feed p) (k+1) 0 u=0 := by
    induction u with
    | zero => rfl
    | succ t ih => rw [state,ih];rfl
  rw [z];rfl

end Rule30.HiddenTile.Ivy.Rim
