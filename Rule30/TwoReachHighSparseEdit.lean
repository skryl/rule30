import Rule30.TwoReachHighSparseInput

/-!
One physical edit changes the selected branch without modifying
the commands. With this packet code the edited packet is itself
a legal packet, even before the first tick after the edit.
-/
namespace Rule30.Two.Reach.High.Sparse
open First
open Rule30.Two.Feedback.Five (Held packet)
open Recurrent (frame toggle)

def edited (t d n : Nat) := toggle (run (input t d) (duration n)) (origin n+7)

theorem single (t d n : Nat) (j : Int) :
    edited t d n j≠run (input t d) (duration n) j ↔ j=origin n+7 :=
  Recurrent.toggle_one _ _ _

def later (t d n k : Nat) : Row := fun j =>
  run (edited t d n) (duration k) (origin (n+k)+j)

private theorem initial (t d n : Nat) (h : n≤first d) :
    Held (toggle (frame (input t d) (3*(10*n))) 7)
      (Dense.tape (Dense.drop (feed t d) (10*n))) 4 := by
  have a := (Dense.visit (feed t d) 3 (10*n)).2
  rw [state,trace,if_pos h] at a
  constructor
  · intro j u
    rw [toggle,if_neg (by omega)]
    exact a.base j u
  have b := Recurrent.changed a.data 7
  rw [show (0:Int)+↑(7:Nat)=7 by rfl,
    show packet 3 ^^^ (1 <<< 7)=packet 4 by rfl] at b
  exact b

private theorem offset (t d n k : Nat) :
    later t d n k=frame (toggle (frame (input t d) (3*(10*n))) 7) (3*(10*k)) := by
  have a : toggle (frame (input t d) (3*(10*n))) 7=
      fun j => edited t d n (j-180*n) := by
    funext j
    rw [edited,toggle,toggle,frame,origin,duration,show 13*(3*(10*n))=390*n by omega,
      show j-6*↑(3*(10*n):Nat)=j-180*n by omega]
    by_cases q : j=7
    · rw [if_pos q,if_pos (by omega)]
    rw [if_neg q,if_neg (by omega)]
  rw [a]
  funext j
  rw [later,frame,Recurrent.translate,origin,duration]
  congr 1 <;> omega

theorem retained (t d n k : Nat) (h : n≤first d) :
    Held (later t d n k) (Dense.tape (Dense.drop (feed t d) (10*(n+k)))) 4 := by
  have b := Dense.advance (initial t d n h) (10*k)
  rw [lock,show Dense.drop (Dense.drop (feed t d) (10*n)) (10*k)=
      Dense.drop (feed t d) (10*(n+k)) by
      funext i;unfold Dense.drop;rw [Nat.mul_add,Nat.add_assoc]] at b
  rw [offset]
  exact b

theorem raw (t d n k : Nat) (h : n≤first d) :
    later t d n k 7=true ∧ later t d n k 4=true := by
  have a := retained t d n k h
  exact ⟨(a.data 7 (by decide)).symm,(a.data 4 (by decide)).symm⟩

/-- The unchanged unary opportunities now do nothing. -/
theorem effect (t d n : Nat) (h : n≤first d) :
    let r := first d+1-n
    let s := last t d+1-n
    sample t d (first d+1) 4=false ∧ later t d n r 4=true ∧
    sample t d (last t d+1) 7=true ∧ later t d n s 7=true ∧
    sample t d (last t d+1) 4=false ∧ later t d n s 4=true := by
  have a := order t d
  dsimp only
  rw [(signal _ _ _).2,(signal _ _ _).1,(signal _ _ _).2]
  simp [raw t d n _ h,show ¬last t d+1≤first d by omega]

end Rule30.Two.Reach.High.Sparse
