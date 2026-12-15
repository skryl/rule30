import Rule30.ForwardLoomSelectCut

/-! The D branch is inside an earlier unmarked high-head
instruction at the U branch's boundary. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (state elapsed)
open Tuned (early late)

variable (d : Nat) (xs : Line)

theorem firstD :
    state program (raw d xs false) (base d xs+7)=
      atPhase 7 (D++(D++suffix xs)) := by
  have a : Pass 0 [some false] 7 [some false] False :=
    (check 0 [some false]).iff (by decide +kernel)
  have g := ready d xs false
  rw [lineEq,lead,stream_append] at g
  have h := a.arrival (D++(D++stream (Books.tail xs)))
  rw [state,Focus.Path.plus]
  change At (At (CTS.initial program (raw d xs false)) (base d xs)) 7=_
  rw [g.1,suffix]
  rw [List.append_assoc,List.append_assoc] at h
  exact h

theorem active :
    state program (raw d xs false) (cut d xs)=atPhase 8 ((early++D)++suffix xs) ∧
    state program (raw d xs false) (cut d xs+1)=atPhase 9 ((late++D)++(suffix xs++D)) := by
  have f : state program (raw d xs false) (cut d xs)=atPhase 8 ((early++D)++suffix xs) := by
    rw [show cut d xs=base d xs+7+1 by unfold cut;omega,Focus.Path.successor,firstD]
    rfl
  refine ⟨f,?_⟩
  rw [Focus.Path.successor,f]
  rfl

theorem interval :
    let w := raw d xs false
    let i := cut d xs
    elapsed program w i<age d xs ∧ age d xs<elapsed program w (i+1) := by
  have l : 42*slot d+22≤3*cut d xs := by
    have e := (lower d xs).1
    have h : 2^d*4≤2^d*((inner xs false).length+2) :=
      Nat.mul_le_mul_left _ (by simp [inner])
    unfold size Lift.size at e
    unfold slot cut
    omega
  have t : 2^(42*slot d+22)≤2^(3*cut d xs) := Nat.pow_le_pow_right (by decide) l
  rw [Nat.pow_add] at t
  have g (i : Nat) (h : i≤index d xs) :=
    (Focus.Path.reaches (p:=program) (w:=raw d xs false) (k:=i)
      (fun j a => (path d xs false).live _ (by omega))).2
  have a := g (cut d xs) (by unfold cut index;omega)
  have b := g (cut d xs+1) (by unfold cut index;omega)
  rw [(active d xs).1] at a
  rw [(active d xs).2,Nat.mul_add,Nat.mul_one] at b
  have c := arrival d xs
  rw [difference,show address d xs=3*cut d xs+18 by unfold address index cut;omega,
    show payload xs true=U++(suffix xs++D) by
      rw [payload,rest,stream_append,suffix,List.append_assoc];rfl] at c
  have p := inequalities (3*cut d xs) (suffix xs)
  unfold gap at c
  dsimp only [atPhase] at *
  omega

end Rule30.SparseTag.Select
