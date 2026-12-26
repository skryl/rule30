import Rule30.SuccinctWestPairFlow

/-! At the same stationary site, the delivered product gates an
independent literal by XOR. The next tick combines that result with
the neighboring branch. On the two-pin launch the first update is
exactly the truth value of the all-time detector proposition. -/
namespace Rule30.Succinct.West.Wave.Pair
open Dock (alarm)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {x : Row} {k : Nat} {u v b z : Bool}

theorem execute (h : Slot x (left k) (seed u v) (register b z)) :
    let t := date k
    run x (t+1) 0=(z ^^ (u && v)) ∧
    run x (t+2) 0=(b ^^ (!v && (!z || u))) := by
  have a := (receive h.1).1
  have c : run x (date k) 1=(u && v) := by
    simpa only [show (11:Nat).testBit 1=true by decide,Bool.and_true] using
      wordAt h.1 1 (by decide)
  have e : run x (date k) 2=false := by
    simpa only [show (11:Nat).testBit 2=false by decide,Bool.and_false] using
      wordAt h.1 2 (by decide)
  have p : run x (date k+1) 0=(z ^^ (u && v)) := by
    change localRule (run x (date k) (-1)) (run x (date k) 0) (run x (date k) 1)=_
    rw [localRule,(both h).2,a,c,Bool.or_self]
  have q : run x (date k+1) 1=false := by
    change localRule (run x (date k) 0) (run x (date k) 1) (run x (date k) 2)=_
    rw [localRule,a,c,e,Bool.or_false,Bool.xor_self]
  have r : run x (date k+1) (-1)=(b ^^ (if z then u else !v) ^^ (z || (u && v))) := by
    change localRule (run x (date k) (-2)) (run x (date k) (-1)) (run x (date k) 0)=_
    rw [localRule,(both h).1,(both h).2,a]
  refine ⟨p,?_⟩
  change localRule (run x (date k+1) (-1)) (run x (date k+1) 0) (run x (date k+1) 1)=_
  rw [localRule,p,q,r]
  cases u <;> cases v <;> cases z <;> cases b <;> rfl

def program (k : Nat) (u v b z : Bool) : Row := fun i =>
  if i=left k-2 then b else if i=left k-1 then z else board k u v i

theorem load (k : Nat) (u v b z : Bool) :
    Slot (program k u v b z) (left k) (seed u v) (register b z) := by
  obtain ⟨a,c⟩ := launch k u v
  constructor
  · constructor
    · intro i l
      rw [program,if_neg (by omega),if_neg (by omega),a i l]
    intro i
    rw [program,if_neg (by omega),if_neg (by omega),c]
  intro i l
  have p : ∀b z,∀i : Fin 2,(register b z).testBit i.val=if i.val=0 then b else z :=
    by decide +kernel
  rw [program,p b z ⟨i,l⟩]
  dsimp
  repeat' first | rfl | omega | split

theorem standard (k : Nat) (u v : Bool) : program k u v false true=board k u v := by
  have z : ∀i : Int,i<left k → board k u v i=stock i := by
    intro i l
    rw [board,put,if_neg (by omega),if_neg (by omega)]
  funext i
  unfold program
  split
  · subst i
    rw [z _ (by omega),Int.sub_eq_add_neg,align]
    rfl
  split
  · subst i
    rw [z _ (by omega),Int.sub_eq_add_neg,align]
    rfl
  rfl

theorem output (k : Nat) (u v : Bool) :
    let x := board k u v
    run x (date k+1) 0=(!(u && v)) ∧
    run x (date k+2) 0=(u && !v) ∧
    (alarm.eventually x ↔ run x (date k+1) 0=true) := by
  have a := execute (load k u v false true)
  rw [standard] at a
  dsimp only at a ⊢
  rw [a.1,a.2,(nand k u v).1]
  cases u <;> cases v <;> decide

end Rule30.Succinct.West.Wave.Pair
