import Rule30.TwoReachHighSparseEdit

/-!
The second comparison is on the Y flag just before the credit
operation. A single edit here suppresses the X rise at every
subsequent pair boundary, leaving the future tape unchanged.
-/
namespace Rule30.Two.Reach.High.Sparse
open First
open Rule30.Two.Feedback.Five (Held eval packet commands run_all)
open Rule30.Two.Feedback.Five.Serial (Input words)
open Recurrent (frame toggle)
open Routing.Op (LeftEq)

private def proofList : Rule30.Two.Feedback.Control.Dense.Steps :=
  [(9,"13333"),(8,"13333"),(8,"13333")]

private theorem checked :
    Rule30.Two.Feedback.Five.check 4 (commands true) proofList 8
      (packet 0 ^^^ (1 <<< 4))=true := by decide +kernel

private theorem repair {x : Row} {f : Input} (a : Held x (Dense.tape f) 0)
    (e : f 0=true) :
    Held (frame (toggle x 4) 3) (Dense.tape (Dense.drop f 1)) 4 := by
  have b := Dense.next a
  rw [e] at b
  have p : LeftEq (toggle x 4) (Rule30.Two.Feedback.Control.Dense.load
      (commands true) (Dense.tape (Dense.drop f 1))) :=
    fun j l => (if_neg (by omega : j≠4)).trans (b.base j l)
  have d := Recurrent.changed a.data 4
  rw [show (0:Int)+↑(4:Nat)=4 by rfl] at d
  have z := run_all (Rule30.Two.Feedback.Five.safe true) p d checked
  rw [show (commands true).length=3 by rfl] at z
  exact z

def changeY (t d : Nat) :=
  toggle (run (input t d) (duration (last t d))) (origin (last t d)+4)

def laterY (t d k : Nat) : Row := fun j =>
  run (changeY t d) (duration k) (origin (last t d+k)+j)

theorem oneY (t d : Nat) (j : Int) :
    changeY t d j≠run (input t d) (duration (last t d)) j ↔ j=origin (last t d)+4 :=
  Recurrent.toggle_one _ _ _

private theorem offsetY (t d k : Nat) :
    laterY t d k=frame (toggle (frame (input t d) (3*(10*last t d))) 4) (3*(10*k)) := by
  have a : toggle (frame (input t d) (3*(10*last t d))) 4=
      fun j => changeY t d (j-180*last t d) := by
    funext j
    rw [changeY,toggle,toggle,frame,origin,duration,show 13*(3*(10*last t d))=390*last t d by omega,
      show j-6*↑(3*(10*last t d):Nat)=j-180*last t d by omega]
    by_cases q : j=4
    · rw [if_pos q,if_pos (by omega)]
    rw [if_neg q,if_neg (by omega)]
  rw [a]
  funext j
  rw [laterY,frame,Recurrent.translate,origin,duration]
  congr 1 <;> omega

theorem reset (t d : Nat) :
    Held (laterY t d 1) (Dense.tape (Dense.drop (feed t d) (10*(last t d+1)))) 3 := by
  let j := 10*last t d
  let f := Dense.drop (feed t d) j
  have a := (Dense.visit (feed t d) 3 (10*last t d)).2
  rw [state,trace,if_neg (Nat.not_le.mpr (order t d)),if_pos (Nat.le_refl _)] at a
  have e : f 0=true := by simp [f,j,Dense.drop,feed]
  have b := Dense.advance (repair a e) 9
  have u : words (Dense.drop f 1) 9=
      [false,false,false,false,true,false,false,false,false] := by
    have v := cut t d (last t d)
    rw [show 10=1+9 by rfl,Dense.words_join] at v
    change [f 0]++words (Dense.drop f 1) 9=_ at v
    simp only [word,List.singleton_append,or_true,decide_true,List.cons.injEq] at v
    exact v.2
  have v : eval (words (Dense.drop f 1) 9) 4=3 := by rw [u];rfl
  have w : Dense.drop (Dense.drop f 1) 9=Dense.drop (feed t d) (10*(last t d+1)) := by
    funext r;unfold f j Dense.drop;congr 1;omega
  rw [v,w,←Recurrent.frame_add] at b
  rw [offsetY]
  exact b

theorem sustained (t d k : Nat) :
    Held (laterY t d (k+1))
      (Dense.tape (Dense.drop (feed t d) (10*(last t d+(k+1))))) 3 := by
  induction k with
  | zero => exact reset t d
  | succ k ih =>
    have a := Dense.advance ih 10
    have q := order t d
    rw [cut,decide_eq_false (by omega),decide_eq_false (by omega),gate] at a
    have b : Dense.drop (Dense.drop (feed t d) (10*(last t d+(k+1)))) 10=
        Dense.drop (feed t d) (10*(last t d+(k+1+1))) := by
      funext r;unfold Dense.drop;congr 1;omega
    rw [b,offsetY,←Recurrent.frame_add] at a
    rw [offsetY,show 3*(10*(k+1+1))=3*(10*(k+1))+3*10 by omega]
    exact a

theorem reversed (t d k : Nat) :
    let n := last t d+(k+1)
    sample t d n 7=true ∧ sample t d n 4=false ∧
    laterY t d (k+1) 7=false ∧ laterY t d (k+1) 4=true := by
  have e := sustained t d k
  have o := order t d
  dsimp only
  rw [(signal _ _ _).1,(signal _ _ _).2,decide_eq_true (by omega),decide_eq_false (by omega)]
  exact ⟨rfl,rfl,(e.data 7 (by decide)).symm,(e.data 4 (by decide)).symm⟩

end Rule30.Two.Reach.High.Sparse
