import Rule30.FetchStored

/-!
Setting the command at 138, without touching the later selector,
can route either new operand through the very same gate. If the
old upper operand is one and the old selector is zero, changing
the selector alone instead exposes the AND of the two new operands.
-/
namespace Rule30.Fetch

variable {r : Row} {j : Int} {s : Bool} {p : Tape}

theorem switched (h : Ready r j s p) (empty : (p 0).2=false) (q x y : Bool) :
    decision r j q (j-79)=q ∧
    bank r j q q (j-73)=false ∧
    Ready (finish r j q q x y) (j-146) (pick (x,y) q) (fun i => p (i+1)) := by
  have a := (controls h q).2
  have b := (written h q q).2
  have c := resume h q q x y
  rw [empty,(if_blank s q x y).1] at a
  rw [empty,copy,Bool.false_and] at b
  rw [empty,(if_blank s q x y).2] at c
  exact ⟨a,b,c⟩

theorem archived (h : Ready r j false p) (one : (p 0).2=true) (x y : Bool) :
    run r 138 (j-65)=true ∧ run r 163 (j-79)=false ∧
    Ready (finish r j true true x y) (j-146) (x && y) (fun i => p (i+1)) := by
  have a := (overwrite h).2
  have b := (controls h (command false (p 0).2)).2
  have c := resume h true true x y
  rw [ordinary_decision h,(normal false (p 0).1 (p 0).2).1] at b
  rw [one] at a c
  rw [show route false true true true x y=(x && y) by cases x <;> cases y <;> decide] at c
  exact ⟨a,b,c⟩

theorem distinction (h : Ready r j false p) (empty : (p 0).2=false) :
    Ready (finish r j true true true false) (j-146) true (fun i => p (i+1)) := by
  exact (switched h empty true true false).2.2

theorem transmit (h : Ready r j s p) (x y : Bool) :
    let z := write r j x y
    run z 147 (j-146)=pick (x,y) s ∧
    run z 284 (j-211)=pick (x,y) s ∧
    run z 285 (j-211)=command (pick (x,y) s) (p 1).2 := by
  have g := choose_new h x y
  have a := (gate g).2.1
  have b := (overwrite g).2
  rw [← run_add,show j-146-65=j-211 by omega] at a b
  exact ⟨incoming g,a,b⟩

end Rule30.Fetch
