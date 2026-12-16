import Rule30.CompassQueueFlareAnchorCode

/-! External diagnostics only. Every lap accepts two independent inputs in the same cells and returns them one tick later. Restoring the received cells restores the entire row before the following ordinary update. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

abbrev Inputs := Nat → Bool × Bool
variable {x : Row} {q t n : Nat}

def gate (x : Row) (q : Nat) (f : Inputs) (n : Nat) :=
  load (run x (11*n)) q (f n).1 (f n).2
def stream (x : Row) (q : Nat) (f : Inputs) (t : Nat) :=
  if t%11=0 then gate x q f (t/11)
  else if t%11=1 then Rule30.step (gate x q f (t/11))
  else run x t

def column (x : Row) (q : Nat) (f : Inputs) (t : Nat) := stream x q f t 2

theorem sent (x : Row) (q : Nat) (f : Inputs) (n : Nat) :
    stream x q f (11*n)=gate x q f n ∧
    stream x q f (11*n+1)=Rule30.step (stream x q f (11*n)) := by
  rw [stream,if_pos (by omega),show 11*n/11=n by omega,stream,if_neg (by omega),
    if_pos (by omega),show (11*n+1)/11=n by omega]
  exact ⟨rfl,rfl⟩

theorem received (h : Ready x q) (f : Inputs) (n : Nat) :
    let a := (f n).1
    let b := (f n).2
    let y := stream x q f (11*n)
    let z := stream x q f (11*n+1)
    y (atSite q 3)=b ∧ y (atSite q 8)=(!a) ∧ z (atSite q 4)=(!b) ∧
    z (atSite q 9)=a ∧ child z q false true=run x (11*n+1) := by
  dsimp only
  rw [(sent x q f n).2,(sent x q f n).1,gate,run,repair (h.lap n),transfer (h.lap n)]
  simp only [load,child,put,if_neg (show atSite q 3≠atSite q 8 by unfold atSite;omega),
    if_neg (show atSite q 4≠atSite q 9 by unfold atSite;omega),if_true,eq_self,and_self]

theorem leading (x : Row) (q : Nat) (f : Inputs) (n : Nat) (p : 0<n) :
    Rule30.step (stream x q f (11*n-1))=run x (11*n) := by
  rw [stream,if_neg (by omega),if_neg (by omega),←show run x (11*n-1+1)=
    Rule30.step (run x (11*n-1)) by rfl,show 11*n-1+1=11*n by omega]

theorem continued (h : Ready x q) (f : Inputs) (n : Nat) :
    stream x q f (11*n+2)=Rule30.step (child (stream x q f (11*n+1)) q false true) := by
  rw [(received h f n).2.2.2.2,stream,if_neg (by omega),if_neg (by omega)];rfl

theorem regular_step (f : Inputs) (x : Row) (q t : Nat) (p : 2≤t%11) (l : t%11<10) :
    stream x q f (t+1)=Rule30.step (stream x q f t) := by
  rw [stream,if_neg (by omega),if_neg (by omega),stream,if_neg (by omega),if_neg (by omega)]
  rfl

theorem hidden (h : Ready x q) (f : Inputs) : Silent (column x q f) := by
  intro t
  rw [column,stream,←h.silent t,trace]
  split
  · rw [gate,load,put,if_neg (by unfold atSite;omega),put,if_neg (by unfold atSite;omega),
      show 11*(t/11)=t by omega]
  split
  · rw [gate,transfer (h.lap _),child,put,if_neg (by unfold atSite;omega),
      put,if_neg (by unfold atSite;omega)]
    exact congrArg (fun j => run x j 2) (by omega : 11*(t/11)+1=t)
  rfl

def branch (x : Row) (q : Nat) (f : Inputs) (n : Nat) (a b : Bool) (t : Nat) :=
  if t<11*n then stream x q f t else run (load (run x (11*n)) q a b) (t-11*n)
def readingAt (x : Row) (q : Nat) (f : Inputs) (n : Nat) (a b : Bool) (t : Nat) :=
  branch x q f n a b t 2

theorem reset (h : Ready x q) (f : Inputs) (n : Nat) (c d : Bool) :
    child (stream x q f (11*n+1)) q c d=Rule30.step (load (run x (11*n)) q c d) := by
  rw [(sent _ _ _ _).2,(sent _ _ _ _).1,gate,rewrite (h.lap n)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
