import Rule30.CopperTrillBridge

/-! Three successive raw returns share site 2. A one-cell toggle at any return reverses the final parity input. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

open Carillon (pair result translated mark)
variable (u : Pins) (n k : Nat) (e : Row)

def line (u : Pins) (n k : Nat) (e : Row) (i : Nat) :=
  run (board u n e) (period*(start n k+i))

def Here (u : Pins) (n k i : Nat) (x : Row) (b : Bool) :=
  Station x (Coda.program (script u n)) (start n k+i) (datum (Carillon.pair (active b)))

theorem states (i : Nat) (l : i≤3) : Here u n k i (line u n k e i) (score u i) := by
  have h := Coda.arrived (script u n) e (start n k+i)
  have a := stageBound k
  have z : runAt (script u n) (start n k+i)=active (score u i) := by
    rw [start,Nat.add_assoc _ (10*stage k),block _ _ _ _ (entranceState _ _ _) (by omega),
      atSlot,if_neg (by omega)]
    dsimp only
    rw [show (10*stage k+i)/10=stage k by omega,show (10*stage k+i)%10=i by omega,
      if_neg (by omega),if_pos rfl]
  rw [z] at h
  exact h

def change (u : Pins) (i : Nat) :=
  if i=0 then u.a else if i=1 then u.b else if i=2 then u.c else true

theorem gateAt (i : Nat) (l : i≤3) :
    script u n (start n k+i)=swing (change u i) := by
  have := stageBound k
  rw [start,Nat.add_assoc _ (10*stage k),inside _ _ _ _ (by omega),
    gate,if_neg (by omega),show (10*stage k+i)%10=i by omega,change]
  obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  all_goals rfl

variable {u n k} {i : Nat} {b : Bool} {x : Row}

theorem Here.invert (h : Here u n k i x b) : Here u n k i (Carillon.flip x) (!b) := by
  obtain ⟨v,w,z⟩ := Register.cells h.2
  let t := datum (Carillon.pair (active (!b)))
  have a : Carillon.flip x=assign x 0 t.a t.b t.c := by
    funext j
    by_cases m : j=0
    · subst j;rw [Carillon.flip,if_neg (by decide),v];cases b <;> rfl
    by_cases p : j=1
    · subst j;rw [Carillon.flip,if_neg (by decide),w];cases b <;> rfl
    by_cases l : j=2
    · subst j;rw [Carillon.flip,if_pos rfl,z];cases b <;> rfl
    simp [Carillon.flip,assign,m,p,l]
  rw [a]
  exact Station.replace h _

theorem Here.next (h : Here u n k i x b) (l : i<3) :
    Here u n k (i+1) (run x period) (b ^^ change u i) := by
  have q := Station.each h 1
  rw [Nat.mul_one,Nat.add_assoc,Register.history,Register.history,Coda.program,
    show script u n (start n k+i+0)=swing (change u i) from gateAt u n k i (by omega),translated] at q
  have v : swing (change u i) (active b)=active (b ^^ change u i) := by
    cases b <;> cases change u i <;> rfl
  rw [v] at q
  exact q

end Rule30.Copper.Trill
