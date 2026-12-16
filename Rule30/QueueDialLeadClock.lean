import Rule30.QueueDialLeadWave

/-! A passive receiver at site two uses every ordinary tick, including the prelude to the five-tick transition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000


open CyclicScan
open Packet (Has)
open QueueVeto.Compare (Pairs)


def pin (k : Nat) : Int := 80+286*↑k
def anchor (k : Nat) := pin k-19
def due (k : Nat) := 149+572*k
def clocked (x : Row) := trace x 2

variable {x : Row} {k : Nat} {e : Bool}

theorem away (h : Entry x (pin k) e) :
    Base x (pin k-169) (18-71*5) := by
  have a := Flare.Back.past (field h)
  rw [show pin k-9-32*↑(5:Nat)=pin k-169 by omega] at a
  exact a

theorem initial (h : Entry x (pin k) e) (a : 0<k) (t : Nat) (l : t<28) :
    clocked x t=Flare.Mill.Socket.clock t := by
  rw [clocked,trace,(away h).below t 2 (by unfold pin;omega),Flare.Mill.Socket.clock]
  exact Flare.same (by unfold pin;omega)

theorem quiet (h : Entry x (pin k) false) (a : 0<k) : Quiet (clocked x) := by
  intro t
  by_cases g : t<28
  · exact initial h a _ g
  rw [clocked,trace,show t=5+(t-5) by omega,hold h _ _ (by unfold pin;omega),
    Flare.Mill.Socket.clock]
  exact Flare.same (by unfold pin;omega)

theorem pulse (h : Entry x (pin k) true) (t : Nat) :
    Flare.Wave (run x (28+t)) (Flare.site (4+22*k)) t := by
  have w := send h
  have y : Flare.Wave (run x 28) (pin k-19) 0 := by
    rw [Flare.Wave,show Flare.center (pin k-19) 0=pin k-19 by simp [Flare.center]]
    refine ⟨w.1,?_⟩
    rw [←Flare.Port.shrink _ _ 10 5 (by decide),w.2]
    decide
  rw [run_add,show Flare.site (4+22*k)=pin k-19 by unfold Flare.site pin;omega]
  simpa only [Nat.zero_add] using y.run t

theorem alarm (h : Entry x (pin k) true) (a : 0<k) : Hit (clocked x) (due k) := by
  have p : Flare.Mill.Socket.clock (due k)=true := by
    rw [Flare.Mill.Socket.clock,Flare.same (j:=40+39*17) (by unfold due;omega)]
    decide
  have r : Flare.Mill.Socket.clock (due k-1)=false := by
    rw [Flare.Mill.Socket.clock,Flare.same (j:=40+39*16) (by unfold due;omega)]
    decide
  refine ⟨?_,?_,p,by unfold due;omega,r⟩
  · intro t l
    by_cases g : t<28
    · exact initial h a _ g
    rw [clocked,trace]
    by_cases e : t=due k-1
    · rw [e,r,show due k-1=28+(due k-29) by unfold due;omega]
      exact Flare.Column.contact (pulse h _) (by unfold due Flare.flightTime;omega)
    rw [show t=28+(t-28) by omega,
      Flare.Column.incoming (pulse h _) (by unfold due at l e;unfold Flare.flightTime;omega),
      Flare.Column.idle,Flare.Mill.Socket.clock]
    exact Flare.same (by unfold Flare.Column.offset Flare.site;omega)
  rw [clocked,trace,show due k=28+(due k-28) by unfold due;omega]
  exact Flare.Column.contact (pulse h _) (by unfold due Flare.flightTime;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
