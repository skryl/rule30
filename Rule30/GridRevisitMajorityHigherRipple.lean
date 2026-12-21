import Rule30.GridRevisitMajorityHigherBand

/-!
A timed increment by the surviving marker. Four successive contacts on the fastest westward ray give two carries and both affected higher digits. The incoming quotient above the three low digits stays on a 384-tick carrier.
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

namespace Higher.Ripple
open Field.Crystal

def word : Nat := 0x1e584af3

def carry (j : Nat) (b : Bool) := j.testBit 0 && b
def carryNext (j : Nat) (b : Bool) := j.testBit 1 && carry j b
def low (j : Nat) (b : Bool) := j.testBit 0 ^^ b
def middle (j : Nat) (b : Bool) := j.testBit 1 ^^ carry j b
def high (j : Nat) (b : Bool) := j.testBit 2 ^^ carryNext j b

theorem increment (i : Nat) (b : Bool) :
    (low (i%8) b).toNat + 2*(middle (i%8) b).toNat + 4*(high (i%8) b).toNat =
      (i+b.toNat)%8 := by
  rw [show (i+b.toNat)%8=(i%8+b.toNat)%8 by cases b <;> simp <;> omega]
  have e : ∀ j : Fin 8, (low j.val b).toNat + 2*(middle j.val b).toNat +
      4*(high j.val b).toNat=(j.val+b.toNat)%8 := by cases b <;> decide +kernel
  exact e ⟨i%8,by omega⟩

def contact (j : Nat) (b : Bool) :=
  moves (Range.pack (closeWord 31 word j b) 29) (2+b.toNat)

def checks (j : Nat) (b v : Bool) :=
  let z := contact j b
  let s := insert z 5 (!v)
  check z 5 (!b) && check (moves s 10) 20 (low j v) &&
    check (moves s 11) 24 (!carry j v) && check (moves s 12) 26 (middle j v) &&
    check (moves s 13) 28 (carryNext j v) && check (moves s 14) 30 (high j v) &&
    check (moves (insert (moves s 13) 28 (!carryNext j v)) 1) 30 (!high j v)

theorem cycles : ready 8 31 word := by unfold ready; decide +kernel

theorem works (j : Nat) (b v : Bool) (hj : j<8) : checks j b v=true := by
  have q : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> cases v <;> decide +kernel

variable {x : Tape} {n i j : Nat} {b : Bool}

theorem physical (hn : 2≤n) (h : live x n i b) (p : Window x n 31 word.testBit) :
    Future x (n+31) (Twin.train (outgoing 8 31 word) [] (i/8)).reverse ∧
    Holds (steps x (48*i+99)) n 29 (contact (i%8) b) := by
  have h' : live x n (8*(i/8)+i%8) b := by rw [show 8*(i/8)+i%8=i by omega];exact h
  obtain ⟨g,q⟩ := transport h' p cycles
  have f := follows hn (start (l:=29) hn q) (2+b.toNat)
  rw [←steps_add,time,show 48*(8*(i/8)+i%8)+(97-b.toNat)+(2+b.toNat)=48*i+99 by
    cases b <;> simp <;> omega] at f
  exact ⟨g,f⟩

theorem pin (hn : 2≤n) (h : live x n i b) (p : Window x n 31 word.testBit) :
    steps x (48*i+99) (n+5)=(!b) := by
  have e := works (i%8) b b (by omega)
  simp only [checks,Bool.and_eq_true] at e
  exact report (physical hn h p).2 (by decide) e.1.1.1.1.1.1

def Outputs (x : Tape) (n j : Nat) (b : Bool) :=
  steps x 10 (n+20)=low j b ∧ steps x 11 (n+24)=(!carry j b) ∧
  steps x 12 (n+26)=middle j b ∧ steps x 13 (n+28)=carryNext j b ∧
  steps x 14 (n+30)=high j b ∧
  push (RingScan.replace (steps x 13) (n+28) (!carryNext j b)) (n+30)=(!high j b)

theorem trial (hn : 2≤n) (h : live x n i b) (p : Window x n 31 word.testBit) (v : Bool) :
    Outputs (RingScan.replace (steps x (48*i+99)) (n+5) (!v)) n (i%8) v := by
  have e := works (i%8) b v (by omega)
  simp only [checks,Bool.and_eq_true] at e
  have u := change (physical hn h p).2 5 (!v)
  have d := follows hn u 13
  exact ⟨report (follows hn u 10) (by decide) e.1.1.1.1.1.2,
    report (follows hn u 11) (by decide) e.1.1.1.1.2,
    report (follows hn u 12) (by decide) e.1.1.1.2,
    report d (by decide) e.1.1.2,report (follows hn u 14) (by decide) e.1.2,
    report (follows hn (change d 28 _) 1) (by decide) e.2⟩

theorem run (hn : 2≤n) (h : live x n i b) (p : Window x n 31 word.testBit) :
    Outputs (steps x (48*i+99)) n (i%8) b := by
  have u := trial hn h p b
  have eq : RingScan.replace (steps x (48*i+99)) (n+5) (!b)=steps x (48*i+99) := by
    funext r
    by_cases hr : r=n+5
    · simp [RingScan.replace,hr,pin hn h p]
    simp [RingScan.replace,hr]
  rwa [eq] at u

end Higher.Ripple

end Rule30.Grid.Revisit.Majority
