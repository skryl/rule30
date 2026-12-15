import Rule30.ForwardLoomLiftTrace

/-! The rejected sample is taken strictly inside the negative
branch's active step reading the first generated D's one. -/
namespace Rule30.SparseTag.Lift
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

variable (d : Nat) (xs : Line)

theorem firstOne :
    state program (raw d xs false) (joint d xs+1)=atPhase 1 (early++Books.following xs) := by
  rw [recover,Books.firstOne]

theorem afterOne :
    state program (raw d xs false) (joint d xs+2)=
      atPhase 2 (late++(Books.following xs++token (some false))) := by
  rw [recover,Books.afterOne]

theorem interval :
    let N := joint d xs
    let w := raw d xs false
    elapsed program w (N+1)<age d xs ∧ age d xs<elapsed program w (N+2) := by
  let N := joint d xs
  have g (r : Nat) (l : r≤3) := (Focus.Path.reaches
    (p:=program) (w:=raw d xs false) (k:=N+r)
      (fun i e => (path d xs false).live i (by unfold N at e;unfold index;omega))).2
  have a := g 1 (by decide)
  have b := g 2 (by decide)
  rw [show N=joint d xs from rfl,firstOne,Nat.mul_add,Nat.mul_one] at a
  rw [show N=joint d xs from rfl,afterOne,Nat.mul_add] at b
  have c := arrival d xs
  rw [difference,Books.payload,if_pos rfl,List.append_nil,address,Duel.address,Nat.mul_add] at c
  have e : launch 0 (raw d xs false)+gap d+age d xs=
      launch (3*N+9) (positive++Books.following xs) := c
  have p : 2^(42*(2^d-1)+31)≤2^(3*N) := Nat.pow_le_pow_right (by decide) (lower d xs).2.1
  rw [Nat.pow_add] at p
  have u := beforeCut (3*N) (Books.following xs)
  have v := later (3*N) (Books.following xs)
  change launch 0 (raw d xs false)+elapsed program (raw d xs false) (N+1)=
      launch (3*N+3) (early++Books.following xs) at a
  change launch 0 (raw d xs false)+elapsed program (raw d xs false) (N+2)=
      launch (3*N+6) (late++(Books.following xs++token (some false))) at b
  have := Nat.two_pow_pos (42*(2^d-1))
  unfold gap Depth.gap Tuned.gap at e
  dsimp only [N] at *
  omega

end Rule30.SparseTag.Lift
