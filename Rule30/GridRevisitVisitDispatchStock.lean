import Rule30.GridRevisitVisitDispatchReturn

/-!
The eastern periodic limit. Align the west cuts of all finite countdowns. Every finite time interval has a long enough countdown agreeing throughout that interval, even on the whole western suffix.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

def panel (a : Nat) : Tape :=
  prefixTape gate (base (phase 3 a) true (drop (side 3 true a) 5))

def stock (a : Nat) : Row := fun z =>
  if 292<z then (Field.raw true).testBit ((292-z)%20).toNat
  else panel a (292-z).toNat

def strip (a t : Nat) : Tape := fun r => run (stock a) t (↑t-↑r)

variable {x : Tape} {a t n i r j : Nat} {z : Int}

theorem periodic (a : Nat) (z : Int) (l : 292<z) :
    stock a (z+20)=stock a z := by
  rw [stock,stock,if_pos (by omega),if_pos l,show 292-(z+20)=(292-z)-20 by omega,
    show (292-z-20)%20=(292-z)%20 by omega]

theorem agree (a i : Nat) (z : Int) (l : z≤292+20*↑i) :
    stock a z=records i (panel a) (292+20*↑i-z).toNat := by
  induction i with
  | zero =>
    rw [stock,if_neg (by omega),records]
    congr 1
  | succ i ih =>
    rw [records,prefixTape,Rec.concat,show extent true=20 from rfl]
    by_cases p : 292+20*↑i<z
    · rw [if_pos (by omega),stock,if_pos (by omega)]
      congr 1
      omega
    rw [if_neg (by omega),ih (by omega)]
    change records i (panel a) _=records i (panel a) _
    congr 1
    omega

theorem shifted (a i : Nat) (z : Int) (l : z≤292+20*↑i) :
    stock a z=row (input i a 3 true) (z-↑(port i)) := by
  have g : (port i : Int)=308+20*↑i := by unfold port Saturate.cut;omega
  rw [agree a i _ l,RingScan.row,if_neg (by omega),input,Saturate.seed,Rec.concat,if_neg (by omega)]
  rw [show (-(z-↑(port i))).toNat-16=(292+20*↑i-z).toNat by omega]
  rfl

theorem coincide (a i t : Nat) (z : Int) (l : z+↑t≤292+20*↑i) :
    run (stock a) t z=run (row (input i a 3 true)) t (z-↑(port i)) := by
  induction t generalizing z with
  | zero => exact shifted a i z (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega),
      show z-1-↑(port i)=z-↑(port i)-1 by omega,
      show z+1-↑(port i)=z-↑(port i)+1 by omega]

theorem limit (a i t : Nat) (l : 2*t≤292+20*i) :
    strip a t=drop (steps (input i a 3 true) t) (port i) := by
  funext r
  rw [←cells_eq,strip,coincide a i t _ (by omega),cells,
    show ↑t-↑r-↑(port i)=(↑t:Int)-↑(port i+r:Nat) by omega]

theorem loaded (a : Nat) : strip a 0=side 3 true a := by
  rw [limit a 0 0 (by decide),steps]
  exact untouched _ _ _ _

theorem blank (a : Nat) (z : Int) (l : z< -(5+24*↑a)) : stock a z=false := by
  have e := congrFun (loaded a) (-z).toNat
  rw [strip,run,show ↑(0:Nat)-↑(-z).toNat=z by omega] at e
  exact e.trans ((edge _ _ _).2 _ (by omega))

theorem count (a j : Nat) : strip a (time j)=side 3 true (a+17+j) := by
  rw [limit a (time j) _ (by omega)]
  exact (pair _ _ _ _ (by unfold time;omega : j≤time j)).2

theorem next (a j : Nat) : strip a (time (j+1))=fillTrace history (strip a (time j)) := by
  rw [count,count,←show stack 1=history from rfl,add,Nat.add_assoc (a+17)]

end Dispatch

end Rule30.Grid.Revisit.Visit
