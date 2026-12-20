import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakePeriod

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Feed one contact into an infinite series. A high clears the old
count and leaves a low register. A low always leaves either a
positive count or a high register. The next digit adds the
register to the count and a comparison turns its positivity
into the new register. Thus each 152-ray record adds exactly
the value of the original contact.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def bridge (s : Tape) := beforeStep false false .up (Select.load false s)
def count (b : Bool) (i : Nat) := if b then 0 else i
def data (b : Bool) (i : Nat) := (!b) && (i==0)

variable {b : Bool}

theorem activate (i : Nat) (hn : 2≤n) (h : Running x n (count b i) (data b i))
    (d : drop x n=bridge s) :
    Running (steps x 588) (n+872) 0 (!b) ∧ drop (steps x 588) (n+872)=s := by
  obtain ⟨v,f⟩ := afterStep (op:=.up) (a:=false) (b:=false) (s:=Select.load false s)
    hn h d (by simp [Legal])
  have g := Select.branch (pol:=false) (by omega) v f
  have a : Select.test false (update (count b i) .up (sum (data b i) false false)==0)=(!b) := by
    cases b <;> cases i <;> simp [count,data,Select.test,update,sum]
  rw [a,←steps_add,Nat.add_assoc] at g
  exact g

theorem pump (hn : 2≤n) (h : Running x n 0 (!b)) (d : drop x n=stock) (j : Nat) :
    Running (steps x (96*j)) (n+152*j) (if b then j else 0) (!b) ∧
    drop (steps x (96*j)) (n+152*j)=stock := by
  induction j with
  | zero => simpa using And.intro h d
  | succ j ih =>
    have g := advance (by omega) ih.1 (ih.2.trans copies) stable
    have e : (if b then j else 0)+(!(!b)).toNat=if b then j+1 else 0 := by
      cases b <;> rfl
    rw [e,←steps_add,Nat.add_assoc] at g
    rw [Nat.mul_succ,Nat.mul_succ]
    exact g

theorem trigger (hn : 2≤n) (h : Running x n i true) (d : drop x n=mode false (bridge stock))
    (b : Bool) (j : Nat) :
    let y := steps (set x n b) (639+96*j)
    Running y (n+962+152*j) (if b then j else 0) (!b) ∧
    drop y (n+962+152*j)=stock := by
  obtain ⟨m,f⟩ := switch (s:=reserve 5 (bridge stock)) hn h d b
  rw [reserve,Repeat.packed] at f
  obtain ⟨a,e⟩ := activate (b:=b) i (by omega) m f
  rw [←steps_add,Nat.add_assoc] at a e
  rw [steps_add]
  exact pump (by omega) a e j

theorem report (hn : 2≤n) (h : Running x n i true) (d : drop x n=mode false (bridge stock))
    (b : Bool) (j : Nat) :
    steps (set x n b) (639+96*(j+1)+9) (n+962+152*(j+1))=(!b) := by
  obtain ⟨g,v⟩ := trigger hn h d b (j+1)
  rw [steps_add,zeroBit g (by exact (congrFun v 0).trans rfl)]
  cases b <;> simp

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
