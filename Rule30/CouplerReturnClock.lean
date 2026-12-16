import Rule30.CouplerReturnSweep

/-! All halvings have exactly twenty tag commands per incoming
symbol. Their combined cost depends on input length alone. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}

open Weave (clock cost middle)
def table (P : Word) := (machine P).compile
def prog (P : Word) := Weave.program (table P)
def begin (P w : Word) := Weave.start (table P) (false,w)
def date (q h : Nat) := 20*((2^(h+1)-1)*(4*q+3))

theorem transfer (P w : Word) :
    (middle (Weave.stream (table P) (false,w))).length=12*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change (middle ((c::w).flatMap ((table P).write false))).length=_
    rw [List.flatMap_cons,middle,List.flatMap_append,List.length_append,
      ←middle,←middle,show (middle ((table P).write false c)).length=12 by cases c <;> rfl,
      List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact congrArg (fun k => k+12) ih

theorem turnCost (P w : Word) : cost (table P) (false,w)=20*w.length := by
  rw [cost,transfer]
  change 8*w.length+12*w.length=_
  omega

theorem advance (P : Word) (s : Weave.State) (i j : Nat) :
    clock (table P) s (i+j)=clock (table P) s i+
      clock (table P) ((machine P).state s i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,clock,ih,clock,Nat.add_assoc,table,Machine.simulated,
      Machine.simulated,Machine.advance]

theorem elapsed (P : Word) (x : w.length=length q h) :
    clock (table P) (false,w) (h+1)=date q h := by
  induction h generalizing w with
  | zero =>
    rw [clock,clock,Weave.state,turnCost,x,date,length,Nat.zero_add,Nat.pow_zero,
      Nat.one_mul]
  | succ h ih =>
    have e : w.length=2*length q h := by
      rw [x,length,Nat.pow_succ',Nat.mul_assoc];rfl
    have f : (thin w).length=length q h := by rw [Track.thin_length,e];omega
    rw [show h+1+1=1+(h+1) by omega,advance,clock,clock,Weave.state,
      turnCost,Nat.zero_add,Machine.state,Machine.state,Track.halve,e,show
      2*length q h%2=0 by omega,show decide (0=1)=false by decide,ih f,
      date,date,←Nat.mul_add]
    have g : 2^(h+1+1)-1=2^(h+1)+(2^(h+1)-1) := by
      have := Nat.two_pow_pos (h+1)
      rw [Nat.pow_succ];omega
    rw [g,Nat.add_mul,length,show 2^(h+1)=2*2^h from Nat.pow_succ',Nat.mul_assoc 2]

theorem ready (P : Word) (x : Reads w q h b) :
    ∃ v,iterateSource CTS.next (begin P w) (date q h)=Weave.start (table P) (true,v) ∧
      plate v q b := by
  obtain ⟨v,e,z⟩ := sweep P x
  refine ⟨v,?_,z⟩
  rw [←elapsed P x.1,begin,table,Machine.reached,e]

theorem repeated (g : Shape P q) (x : Reads w q h true) (n : Nat) :
    iterateSource CTS.next (begin P w) (clock (table P) (false,w) (h+2+n))=
      Weave.start (table P) (true,ring P q) := by
  rw [begin,table,Machine.reached,active g x]

end Rule30.Coupler.Return
