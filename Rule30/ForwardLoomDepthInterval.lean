import Rule30.ForwardLoomDepthBoundary

/-! The rejected sample is taken strictly inside the negative
branch's active step reading the first generated D's one. -/
namespace Rule30.SparseTag.Depth
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, limit → rankLimit
open Focus.Path (state elapsed seed)
open Tuned (early late)

private def positive := [true,false,false,false]

private theorem multiple (p : Nat) (v : Bits) (r : Nat) :
    launch (p+r) v=2^p*launch r v := by rw [formula,formula,Nat.pow_add,Nat.mul_assoc]

private theorem beforeCut (p : Nat) (w : Bits) :
    launch (p+3) (early++w)+2^p*1224=launch (p+9) (positive++w) := by
  rw [added,added,multiple,multiple,show rankLimit (p+3) early=rankLimit (p+9) positive by
    simp [early,positive,rankLimit]]
  rw [show launch 3 early=1198392 by decide,show launch 9 positive=1199616 by decide]
  omega

private theorem later (p : Nat) (w : Bits) :
    launch (p+9) (positive++w)<launch (p+6) (late++(w++token (some false))) := by
  rw [←List.append_assoc,added,added,added,show rankLimit (p+6) late=rankLimit (p+9) positive by
    simp [late,positive,rankLimit],multiple p positive,multiple p late]
  rw [show launch 9 positive=1199616 by decide,show launch 6 late=1198400 by decide,
    show digit (token (some false))=1198388 by decide]
  have h : 2^p≤2^(rankLimit (p+6) (late++w)) :=
    Nat.pow_le_pow_right (by decide) (by unfold rankLimit;omega)
  have := Nat.two_pow_pos p
  omega

variable (m : Nat)

theorem entered :
    state program (raw m m false) (joint m)=opening m false := (reaches m false).1

theorem firstOne :
    state program (raw m m false) (joint m+1)=atPhase 1 (early++rest m) := by
  rw [Focus.Path.successor,entered]
  rfl

theorem afterOne :
    state program (raw m m false) (joint m+2)=
      atPhase 2 (late++(rest m++token (some false))) := by
  rw [Focus.Path.successor,firstOne]
  rfl

theorem interval :
    let N := joint m
    let w := raw m m false
    elapsed program w (N+1)<age m ∧ age m<elapsed program w (N+2) := by
  let N := joint m
  have g (r : Nat) (l : r≤3) := (Focus.Path.reaches
    (p:=program) (w:=raw m m false) (k:=N+r)
      (fun i e => (path m false).live i (by unfold N at e;unfold index;omega))).2
  have a := g 1 (by decide)
  have b := g 2 (by decide)
  rw [show N=joint m from rfl,firstOne,Nat.mul_add,Nat.mul_one] at a
  rw [show N=joint m from rfl,afterOne,Nat.mul_add] at b
  have c := arrival m
  rw [difference,payload,if_pos rfl,List.append_nil,address,index,Nat.mul_add] at c
  have e : launch 0 (raw m m false)+gap m+age m=
      launch (3*N+9) (positive++rest m) := c
  have p : 2^(42*m+31)≤2^(3*N) := Nat.pow_le_pow_right (by decide) (lower m).2
  rw [Nat.pow_add] at p
  have u := beforeCut (3*N) (rest m)
  have v := later (3*N) (rest m)
  change launch 0 (raw m m false)+elapsed program (raw m m false) (N+1)=
      launch (3*N+3) (early++rest m) at a
  change launch 0 (raw m m false)+elapsed program (raw m m false) (N+2)=
      launch (3*N+6) (late++(rest m++token (some false))) at b
  have := Nat.two_pow_pos (42*m)
  unfold gap Tuned.gap at e
  dsimp only [N] at *
  omega

end Rule30.SparseTag.Depth
