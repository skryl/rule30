import Rule30.GridRevisitMajorityHigherBand

/-!
A 27-ray return computes a three-input full adder. A live marker supplies one bit. The other two are consecutive low bits of the unbounded group count. Forcing the marker's raw cell after they meet replaces it in every output.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Adder
open Field.Crystal

def word : Nat := 0x681b1f3

def digit (j : Nat) (k : Nat) := j.testBit k

def total (j : Nat) (b : Bool) := digit j 0 ^^ digit j 1 ^^ b

def carry (j : Nat) (b : Bool) := (digit j 0 && digit j 1) || ((digit j 0 ^^ digit j 1) && b)

def contact (j : Nat) (b : Bool) :=
  moves (Range.pack (closeWord 27 word j b) 25) (5+b.toNat)

def checked (j : Nat) (b v : Bool) :=
  let z := contact j b
  let s := insert z 11 (!v)
  check z 11 (!b) && check (moves s 2) 13 (total j v) &&
    check (moves s 6) 19 (total j v) && check (moves s 11) 26 (carry j v)

theorem cycles : ready 4 27 word := by unfold ready; decide +kernel

theorem works (j : Nat) (b v : Bool) (hj : j<4) : checked j b v=true := by
  have q : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases q with rfl|rfl|rfl|rfl <;> cases b <;> cases v <;> decide +kernel

variable {x : Tape} {n i j : Nat} {b : Bool}

theorem physical (hn : 2≤n) (h : live x n i b) (p : Window x n 27 word.testBit) :
    Future x (n+27) (Twin.train (outgoing 4 27 word) [] (i/4)).reverse ∧
    Holds (steps x (48*i+102)) n 25 (contact (i%4) b) := by
  have h' : live x n (4*(i/4)+i%4) b := by rw [show 4*(i/4)+i%4=i by omega];exact h
  obtain ⟨g,q⟩ := transport h' p cycles
  have f := follows hn (start (l:=25) hn q) (5+b.toNat)
  rw [←steps_add,time,show 48*(4*(i/4)+i%4)+(97-b.toNat)+(5+b.toNat)=48*i+102 by
    cases b <;> simp <;> omega] at f
  exact ⟨g,f⟩

theorem pin (hn : 2≤n) (h : live x n i b) (p : Window x n 27 word.testBit) :
    steps x (48*i+102) (n+11)=(!b) := by
  have e := works (i%4) b b (by omega)
  simp only [checked,Bool.and_eq_true] at e
  exact report (physical hn h p).2 (by decide) e.1.1.1

def Outputs (x : Tape) (n j : Nat) (b : Bool) :=
  steps x 2 (n+13)=total j b ∧ steps x 6 (n+19)=total j b ∧ steps x 11 (n+26)=carry j b

theorem trial (hn : 2≤n) (h : live x n i b) (p : Window x n 27 word.testBit) (v : Bool) :
    Outputs (RingScan.replace (steps x (48*i+102)) (n+11) (!v)) n (i%4) v := by
  have e := works (i%4) b v (by omega)
  simp only [checked,Bool.and_eq_true] at e
  have u := change (physical hn h p).2 11 (!v)
  exact ⟨report (follows hn u 2) (by decide) e.1.1.2,
    report (follows hn u 6) (by decide) e.1.2,report (follows hn u 11) (by decide) e.2⟩

theorem run (hn : 2≤n) (h : live x n i b) (p : Window x n 27 word.testBit) :
    steps x (48*i+104) (n+13)=total (i%4) b ∧
    steps x (48*i+108) (n+19)=total (i%4) b ∧
    steps x (48*i+113) (n+26)=carry (i%4) b := by
  have u := trial hn h p b
  have eq : RingScan.replace (steps x (48*i+102)) (n+11) (!b)=steps x (48*i+102) := by
    funext r
    by_cases hr : r=n+11
    · simp [RingScan.replace,hr,pin hn h p]
    simp [RingScan.replace,hr]
  rw [eq,Outputs,←steps_add,←steps_add,←steps_add] at u
  exact u

end Higher.Adder

end Rule30.Grid.Revisit.Majority
