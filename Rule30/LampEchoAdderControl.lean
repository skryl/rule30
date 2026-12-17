import Rule30.LampEchoAdderTable

/-!
First form OR and write it twice. The following test replaces only
the first of these copies, just after the write. With the actual
value in place no cell changes. The second NAND then gives XNOR.
-/
namespace Rule30.Quick.LampEcho.Adder

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable (a b : Bool) (u : Nat)

def copies := run (start a b u) 4327
def replaceCopy (v : Bool) := set (copies a b u) 1 v
def compare (v : Bool) := run (replaceCopy a b u v) 16

theorem controls : Beat (run (start a b u) 4319) (a || b) ∧
    run (start a b u) 4319 4=(a || b) ∧
    run (start a b u) 4320 3=(!(a || b)) ∧ run (start a b u) 4320 4=true := by
  let x := word (seed a b u) 7
  have p : Five x true true false (a || b) true := (verified a b u false).1
  obtain ⟨l,k,d,e,f⟩ := p
  have r : Pace.Active x := ⟨(ready a b u).stable 7,l⟩
  have c : run (row x) 1 3=(!(a || b)) ∧ run (row x) 1 4=true := by
    change localRule (x.testBit 1) (x.testBit 2) (x.testBit 3)=_ ∧
      localRule (x.testBit 2) (x.testBit 3) (x.testBit 4)=_
    simp [localRule,k,d,e,f]
  have y : Beat (row x) (a || b) := beat r (by rw [Pace.answer,c.1,c.2];simp [nand])
  have z : run (start a b u) 4319=row x := boundary a b u 7
  rw [show 4320=4319+1 by decide,run_add,z]
  exact ⟨y,e,c⟩

theorem written : copies a b u 1=(a || b) ∧ copies a b u 2=(a || b) ∧ copies a b u 4=(a || b) := by
  obtain ⟨x,y,_,z,_⟩ := (verified a b u false).2.1
  rw [copies,show 4327=4263+8*8 by decide,boundary]
  exact ⟨x,y,z⟩

variable (v : Bool)

theorem only :
    replaceCopy a b u v 1=v ∧ replaceCopy a b u v 2=(a || b) ∧ replaceCopy a b u v 4=(a || b) ∧
    ∀ i : Int, i≠1 → replaceCopy a b u v i=copies a b u i := by
  refine ⟨rfl,(written a b u).2.1,(written a b u).2.2,?_⟩
  intro i l
  rw [replaceCopy,set,if_neg l]

theorem compareRow : compare a b u v=row (out (seed a b u) v) := by
  have h := (verified a b u v).2.2.1
  rw [compare,replaceCopy,copies,show 4327=4263+8*8 by decide,boundary,row,
    show (1:Int)=1+↑(0:Nat) by decide,replace]
  exact motion h

theorem second :
    let y := compare a b u v
    y 3=(!v) ∧ y 5=(!(v && (a && b))) ∧
    run y 1 3=v ∧ run y 1 4=(v && !(a && b)) ∧
    Beat y (!(v && !(a && b))) ∧
    (LampRelay.literal.fires y ↔ v=true ∧ (a && b)=false) := by
  let x := out (seed a b u) v
  have p : Five x true true (!v) false (!(v && (a && b))) := (verified a b u v).2.2.2.1
  obtain ⟨l,k,d,e,f⟩ := p
  have r : Pace.Active x := ⟨⟨k.trans l.symm,fun q => Bool.noConfusion (q.symm.trans l)⟩,l⟩
  have c : run (row x) 1 3=v ∧ run (row x) 1 4=(v && !(a && b)) := by
    change localRule (x.testBit 1) (x.testBit 2) (x.testBit 3)=_ ∧
      localRule (x.testBit 2) (x.testBit 3) (x.testBit 4)=_
    rw [k,d,e,f]
    cases v <;> cases a <;> cases b <;> decide
  have y : Beat (row x) (!(v && !(a && b))) := beat r (by
    rw [Pace.answer,c.1,c.2]
    cases v <;> cases a <;> cases b <;> decide)
  dsimp only
  rw [compareRow]
  exact ⟨d,f,c.1,c.2,y,y.literal.trans (by cases v <;> cases a <;> cases b <;> decide)⟩

theorem actual : compare a b u (a || b)=run (start a b u) 4343 := by
  have w := (written a b u).1
  have e : replaceCopy a b u (a || b)=copies a b u := by
    simpa only [replaceCopy,w] using setSite (copies a b u) 1
  rw [compare,e,copies,←run_add]

end Rule30.Quick.LampEcho.Adder
