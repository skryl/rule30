import Rule30.WatchHeadCanalTwinNorDialAlarm

/-! Connect any arrival of the two live input cells, including a
resumed computation, to the tape views and the absolute detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open Rule30.CyclicScan
open ForwardLoom.Braid (view view_run)
open Meter.Thirteen
open TwinGate.Line (Answers)
set_option Elab.async false

def input (z : Twin.Bits) : Two.Data := (!z.2,!z.1)
def rows (y : Nat → Row) (t n i : Nat) := view (y (t+i)) (Tempo.station n)
def contact (t n : Nat) (a : Bool) := t+164+Tempo.reach n (!a)
def Executes (y : Nat → Row) (t n : Nat) (p : Two.Data) :=
  Terminal (rows y t n) p ∧
  Answers y p.2 (contact t n p.1) ∧
  ((∃i,Cycle.alarm y i) ↔ Split.halt p)

variable {x : Row} {y : Nat → Row} {n t : Nat} {p : Two.Data}

theorem execute (g : Start (y t) (Tempo.station n) p)
    (a : ∀i,y (t+i)=run (y t) i)
    (h : Tempo.Delivery y (t+164) n (!p.2) (!p.1)) :
    Executes y t n p := by
  have r : rows y t n=run (view (y t) (Tempo.station n)) := by
    funext i
    rw [rows,a,view_run]
  have q := answers h
  rw [Bool.not_not] at q
  refine ⟨?_,q,q.1.trans (Split.outcome p).symm⟩
  rw [r];exact g.terminal

theorem delivery (g : Start (run x t) (Tempo.station n) p)
    (a : Tempo.Room (t+164) n) :
    Tempo.Delivery (run x) (t+164) n (!p.2) (!p.1) := by
  have r := Trip.emit g
  rw [←run_add] at r
  exact r.route a

theorem natural (g : Start (run x t) (Tempo.station n) p)
    (a : Tempo.Room (t+164) n) :
    Executes (run x) t n p :=
  execute g (run_add x t) (delivery g a)

theorem result (r k : Nat) (p : Twin.Code) (z : Twin.Bits) (e : Row) :
    Executes (run (Trip.seed r k p z e)) (157*k) (Trip.links r 0 k)
      (input (Twin.eval p 0 z k)) := by
  apply natural
  · have g := Trip.terminal (b:=Trip.baseAt r 0 k) (p:=p) (n:=0) (k:=k)
      (Trip.installed r k p z e)
    have a (w : Twin.Bits) : bits (input w)=w := by simp [bits,input]
    rw [Start,a];exact g
  rw [Trip.links,Nat.zero_add]
  exact Tempo.space r _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
