import Rule30.ForwardLoomBooksReturn

/-! The rejected sample is taken strictly inside the negative
branch's active step reading the first generated D's one. -/
namespace Rule30.SparseTag.Books
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, limit → rankLimit
open Focus.Path (state elapsed seed)
open Tuned (early late gap)

private def high := [true,false,false,false]

private theorem multiple (p : Nat) (v : Bits) (r : Nat) :
    launch (p+r) v=2^p*launch r v := by rw [formula,formula,Nat.pow_add,Nat.mul_assoc]

private theorem lower (p : Nat) (w : Bits) :
    launch (p+3) (early++w)+2^p*1224=launch (p+9) (high++w) := by
  rw [added,added,multiple,multiple,show rankLimit (p+3) early=rankLimit (p+9) high by
    simp [early,high,rankLimit]]
  rw [show launch 3 early=1198392 by decide,show launch 9 high=1199616 by decide]
  omega

private theorem later (p : Nat) (w : Bits) :
    launch (p+9) (high++w)<launch (p+6) (late++(w++token (some false))) := by
  rw [←List.append_assoc,added,added,added,show rankLimit (p+6) late=rankLimit (p+9) high by
    simp [late,high,rankLimit],multiple p high,multiple p late]
  rw [show launch 9 high=1199616 by decide,show launch 6 late=1198400 by decide,
    show digit (token (some false))=1198388 by decide]
  have h : 2^p≤2^(rankLimit (p+6) (late++w)) :=
    Nat.pow_le_pow_right (by decide) (by unfold rankLimit;omega)
  have := Nat.two_pow_pos p
  omega

variable (xs : Line)

def following (xs : Line) := stream (tail xs)

theorem firstOne :
    state program (raw xs false) (size xs+1)=atPhase 1 (early++following xs) := by
  rw [Focus.Path.successor,writes]
  rfl

theorem afterOne :
    state program (raw xs false) (size xs+2)=
      atPhase 2 (late++(following xs++token (some false))) := by
  rw [Focus.Path.successor,firstOne]
  rfl

theorem interval :
    let N := size xs
    let w := raw xs false
    elapsed program w (N+1)<age xs ∧ age xs<elapsed program w (N+2) := by
  let N := size xs
  have g (r : Nat) (l : r≤3) := (Focus.Path.reaches
    (p:=program) (w:=raw xs false) (k:=N+r)
      (fun i e => valid xs false i (by unfold N at e;unfold index;omega))).2
  have a := g 1 (by decide)
  have b := g 2 (by decide)
  rw [show N=size xs from rfl,firstOne,Nat.mul_add,Nat.mul_one] at a
  rw [show N=size xs from rfl,afterOne,Nat.mul_add] at b
  have c := arrival xs
  rw [difference,payload,if_pos rfl,List.append_nil,Duel.address,Nat.mul_add] at c
  have e : launch 0 (raw xs false)+gap+age xs=
      launch (3*N+9) (high++following xs) := c
  have p : 2^31≤2^(3*N) := Nat.pow_le_pow_right (by decide) (by unfold N size;omega)
  have u := lower (3*N) (following xs)
  have v := later (3*N) (following xs)
  change launch 0 (raw xs false)+elapsed program (raw xs false) (N+1)=
      launch (3*N+3) (early++following xs) at a
  change launch 0 (raw xs false)+elapsed program (raw xs false) (N+2)=
      launch (3*N+6) (late++(following xs++token (some false))) at b
  unfold gap at e
  dsimp only [N] at *
  omega

end Rule30.SparseTag.Books
