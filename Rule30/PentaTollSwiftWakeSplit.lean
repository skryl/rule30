import Rule30.PentaTollSwiftWakeRulerSweep
import Rule30.CounterSpreadDigit

/-!
Put the origin at the westernmost black cell of the parallel gate
array. The final packet has target C = 0. Its sum and carry arrive
on the same west-moving trajectory at ticks one and two. The carry
then persists with alternating polarity, regardless of all the
other packets. This is only a spatial translation of the finite seed.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 1700000

def gate (a b : Bool) : Inputs := ⟨a,b,false⟩
def word (w : List Inputs) (a b : Bool) := w++[gate a b]
def base (w : List Inputs) : Int := -(12*↑w.length+10)
def row (w : List Inputs) (a b : Bool) : Row :=
  fun j => seed (data (word w a b)) (base w+j)

variable {w : List Inputs} {a b : Bool}

theorem last (w : List Inputs) (a b : Bool) :
    (word w a b)[w.length]?=some (gate a b) := List.getElem?_concat_length

theorem rooted (w : List Inputs) (a b : Bool) : Root (row w a b) := by
  constructor
  · intro j h
    by_cases e : j= -1
    · rw [row,e,base,show -(12*(↑w.length:Int)+10)+(-1)= -(12*↑w.length+11) by omega,
        packet _ _ _ (by decide) (by decide),entry,last]
      rfl
    apply bound
    left
    simp only [base,word,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [row,Int.add_zero,base,packet _ _ _ (by decide) (by decide),entry,last]
  rfl

theorem physical (w : List Inputs) (a b : Bool) (t : Nat) (j : Int) :
    run (row w a b) t j=run (seed (data (word w a b))) t (base w+j) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih,Int.add_assoc,Int.add_sub_assoc]

theorem computed (w : List Inputs) (a b : Bool) :
    ray (row w a b) 1 3=(a ^^ b) ∧ ray (row w a b) 2 3=(a && b) := by
  have s := sumSite (last w a b)
  have c := controlled (w:=data (word w a b)) (i:=w.length)
    (p:=gate a b) (by rw [entry,last])
  rw [slot,Ruler.frame] at c
  rw [ray,ray,physical,physical,
    show base w+(3-↑(1:Nat))=ArrayGate.origin w.length+1 by
      unfold base ArrayGate.origin;omega,
    show base w+(3-↑(2:Nat))= -(address w.length)+↑(2:Nat) by
      unfold base address;omega,s,c]
  exact ⟨rfl,by simp [Inputs.out,gate]⟩

theorem leading {x : Row} (h : Root x) (t : Nat) :
    ray x (t+1) 1=true ∧ ray x (t+2) 2=false := by
  have e : ray x (t+1) 1=true := by
    rw [advance,show (1:Int)-1=0 by decide,(h.after t).high,
      (h.after t).blank _ (by decide)]
    rfl
  refine ⟨e,?_⟩
  rw [show t+2=t+1+1 by omega,advance,show (2:Int)-2=0 by decide,
    show (2:Int)-1=1 by decide,(h.after (t+1)).high,e]
  rfl

theorem alternates {x : Row} (h : Root x) (t : Nat) (l : 2≤t) :
    ray x (t+1) 3= !ray x t 3 := by
  have f := (leading h (t-1)).1
  have g := (leading h (t-2)).2
  rw [Nat.sub_add_cancel (by omega)] at f g
  rw [advance,show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,f,g]
  simp [localRule]

theorem carry (w : List Inputs) (a b : Bool) (n : Nat) :
    ray (row w a b) (2+2*n) 3=(a && b) ∧ ray (row w a b) (2+2*n+1) 3= !(a && b) := by
  have e : ray (row w a b) (2+2*n) 3=(a && b) := by
    induction n with
    | zero => exact (computed w a b).2
    | succ n ih =>
      rw [show 2+2*(n+1)=2+2*n+1+1 by omega,
        alternates (rooted w a b) _ (by omega),alternates (rooted w a b) _ (by omega),
        Bool.not_not,ih]
  exact ⟨e,by rw [alternates (rooted w a b) _ (by omega),e]⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
