import Rule30.QuickLibrarySteerHeard

/-!
Two bits of the growing word record whether a pass still permits a return.
Neither bit is an external control. The ninth row gives the operands,
the tenth row contains the two intermediate results, and the eleventh
row writes the two low bits for the following pass.
-/
namespace Rule30.LampStop
open Packet Quick.Seven.Library.Steer Quick.Seven.Library.Steer.Motor
set_option Elab.async false

variable {x : Row} {j : Int} {w : Nat}

/-- The four fixed and variable cells immediately west of the operands. -/
private theorem ninth (h : Ready x j w) :
    run x 9 (j+28)=false ∧ run x 9 (j+30)=true ∧ run x 9 (j+31)=true := by
  have a : Has x (j+19) 11 0x553 := by
    intro i hi
    have table : ∀ k : Fin 11, (0x553:Nat).testBit k.val=cruise.testBit (19+k.val) := by
      decide
    rw [table ⟨i,hi⟩,h.head.word _ (by omega)]
    congr 1
    change j+↑(19+i:Nat)=j+19+↑i
    omega
  obtain ⟨u,mem,v⟩ := Cone.choices (t:=9) (m:=4) (s:=[12,14]) a (by decide +kernel)
  have p := v 0 (by decide)
  have q := v 2 (by decide)
  have r := v 3 (by decide)
  rw [show j+19+↑(9:Nat)+↑(0:Nat)=j+28 by omega] at p
  rw [show j+19+↑(9:Nat)+↑(2:Nat)=j+30 by omega] at q
  rw [show j+19+↑(9:Nat)+↑(3:Nat)=j+31 by omega] at r
  rw [←p,←q,←r]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> decide

/-- The three Boolean arguments are physical sites j+32 through j+34
on row nine, reading from west to east. -/
def leftBit (a b : Bool) := !(a || b)
def rightBit (a b c : Bool) := leftBit a b || (a ^^ (b || c))

structure Gate (x : Row) (j : Int) : Prop where
  leftBefore : run x 10 (j+31)=false
  rightBefore : run x 10 (j+32)=leftBit (run x 9 (j+32)) (run x 9 (j+33))
  first : run x 11 (j+31)=run x 10 (j+32)
  second : run x 11 (j+32)=rightBit (run x 9 (j+32)) (run x 9 (j+33)) (run x 9 (j+34))

theorem gate (h : Ready x j w) (miss : trigger w=false) : Gate x j := by
  obtain ⟨a,b,c⟩ := ninth h
  have l : run x 10 (j+29)=true := by
    rw [run,step,show j+29-1=j+28 by omega,show j+29+1=j+30 by omega,a,b]
    simp [localRule]
  have r : run x 10 (j+31)=false := by
    rw [run,step,show j+31-1=j+30 by omega,b,c]
    simp [localRule]
  have m : run x 10 (j+30)=false := by
    have p := (h.next miss).head.word 29 (by decide)
    rw [show j+1+↑(29:Nat)=j+30 by omega,show cruise.testBit 29=true by decide,
      run,step,show j+30-1=j+29 by omega,show j+30+1=j+31 by omega,l,r] at p
    exact (show ∀ u, true=localRule true u false → u=false by decide) _ p
  have u : run x 10 (j+32)=leftBit (run x 9 (j+32)) (run x 9 (j+33)) := by
    rw [run,step,show j+32-1=j+31 by omega,show j+32+1=j+33 by omega,c]
    simp [localRule,leftBit]
  have v : run x 10 (j+33)=(run x 9 (j+32) ^^ (run x 9 (j+33) || run x 9 (j+34))) := by
    rw [run,step,show j+33-1=j+32 by omega,show j+33+1=j+34 by omega]
    rfl
  refine ⟨r,u,?_,?_⟩
  · rw [run,step,show j+31-1=j+30 by omega,show j+31+1=j+32 by omega,m,r]
    simp [localRule]
  rw [run,step,show j+32-1=j+31 by omega,show j+32+1=j+33 by omega,r,u,v]
  simp [localRule,rightBit]

/-- 10 in spatial order is impossible. A newly written 11 can be
undone at its first cell after one tick. For 00 the second cell
changed on the preceding tick and has stayed low. -/
theorem fresh (h : Ready x j w) (miss : trigger w=false) :
    let y := run x 11
    (y (j+31)=false ∧ y (j+32)=true) ∨
    (y (j+31)=true ∧ y (j+32)=true ∧ run x 10 (j+31)=false) ∨
    (y (j+31)=false ∧ y (j+32)=false ∧ run x 9 (j+32)=true ∧ run x 10 (j+32)=false) := by
  have p := gate h miss
  dsimp only
  rw [p.first,p.second,p.leftBefore,p.rightBefore]
  cases run x 9 (j+32) <;> cases run x 9 (j+33) <;> cases run x 9 (j+34) <;> decide

end Rule30.LampStop
