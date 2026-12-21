import Rule30.BobbinLogicReturnCyclerMerge
import Rule30.BobbinLogicReturnCyclerRelayRouter

/-!
Turn a transparent phase history into a program on the binary queue.
The two operands are placed once. Their answer can be followed and
preceded by arbitrary words for the next operation. The dispatcher
and the indefinitely increasing bank run from that same seed.
-/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Merge
open Drift (Sends)
open Reel (ticks)
open Relay Relay.Choice
open HiddenTile.Ivy.Fifo (line)

set_option Elab.async false
set_option maxRecDepth 22000

def finish (s : Tape) (q : Digit) := s.tail ++ [q]

def frame (s : Tape) (q : Digit) (l u r : Tape) :=
  Drift.convert s s l ++ u ++ Drift.convert s (finish s q) r

def Starts (s : Tape) := 0 :: s.tail = s

theorem start (j : Nat) : Starts (route j) := rfl

theorem fit {s : Tape} (h : Starts s) (q : Digit) :
    0 :: finish s q = s ++ [q] := by
  rw [finish,← List.cons_append,h]

theorem same {s : Tape} (h : Starts s) (q : Digit) :
    s.length=(finish s q).length := by
  have a := congrArg List.length (fit h q)
  simp only [List.length_cons,List.length_append,List.length_nil] at a
  omega

theorem project {s u v : Tape} (h : Starts s) (g : Sends s u s v)
    (q : Digit) (l r : Tape) :
    turns ⟨0,frame s q l u r⟩ s.length=⟨q,l++v++r⟩ := by
  have a := Drift.realizes s s l rfl
  have b := Drift.realizes s (finish s q) r (same h q)
  have c := (a.join g).join b
  have t := Scale.closes (p:=0) (q:=q) (i:=s) (a:=frame s q l u r)
    (by rw [frame,c.1,fit h])
  rw [frame,c.2] at t
  exact t

theorem price {s : Tape} (h : Starts s) (q : Digit) (l u r : Tape) :
    (frame s q l u r).length ≤ u.length + 120*((s.length+1)/2)^3 + 30*(l.length+r.length) := by
  have a := Drift.size s s l rfl
  have b := Drift.size s (finish s q) r (same h q)
  rw [frame,List.length_append,List.length_append]
  unfold Drift.price at a b
  split at a <;> split at b <;> omega

def pair (x y : Nat) := ticks 2 x ++ ticks 0 y
def sourceWord (j x y : Nat) (q : Digit) (l r : Tape) :=
  Energy.literal 0 (frame (route j) q l (pair x y) r)

theorem budget (j x y : Nat) (q : Digit) (l r : Tape) :
    (sourceWord j x y q l r).length ≤
      5*(x+y + 120*((68+3*j+1)/2)^3 + 30*(l.length+r.length)) := by
  have a := price (start j) q l (pair x y) r
  rw [duration,show (pair x y).length=x+y by rw [pair,List.length_append,
    Reel.ticks_size,Reel.ticks_size]] at a
  rw [sourceWord,Energy.size]
  change 5*_+0 ≤ _
  exact Nat.mul_le_mul_left _ a

theorem multiply (j x y : Nat) (q : Digit) (l r : Tape) :
    let w := sourceWord j x y q l r
    Fifo.read w (stamp w (68+3*j))=⟨q,l++ticks 0 (x+(j+2)*y)++r⟩ := by
  dsimp only
  rw [Fifo.exact,sourceWord,Energy.install,←duration]
  exact project (start j) (affine j x y) q l r

def selector (k : Nat) (a : ArrayCode) := guardR true ++ prepare k true a
def launch (j x y k : Nat) (a : ArrayCode) :=
  sourceWord j x y 0 (guardL true) (selector k a)

theorem after (j x y k : Nat) (a : ArrayCode) :
    turns (Fifo.scan 0 (launch j x y k a)) (68+3*j)=⟨0,layout k (x+(j+2)*y) a⟩ := by
  have t := multiply j x y 0 (guardL true) (selector k a)
  dsimp only at t
  rw [Fifo.exact,selector,←List.append_assoc] at t
  exact t

variable {j x y k : Nat} {b : Bool}

theorem choose (h : Hits k (x+(j+2)*y) b) (a : ArrayCode) :
    turns (Fifo.scan 0 (launch j x y k a)) (68+3*j+Choice.time k)=target b a := by
  rw [turns.add,after,selected h]

theorem halts (h : Hits k (x+(j+2)*y) b) (a : ArrayCode) :
    (∃t,line source (launch j x y k a) t=[]) ↔ drains (target b a) := by
  rw [Fifo.halt,Depth.drop _ (68+3*j+Choice.time k),choose h]

theorem bank (h : Hits k (x+(j+2)*y) b) (v : List Router.Lane) (t : Nat) :
    let w := launch j x y k (Router.wire v)
    Fifo.read w (stamp w (68+3*j+Choice.time k+1+3*t))=⟨4,Router.bank t b v⟩ := by
  dsimp only
  rw [Fifo.exact,turns.add,turns,choose h,Router.ready,Router.advance]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Merge
