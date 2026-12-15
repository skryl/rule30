import Rule30.ForwardLoomSelectTrace

/-! Exact launch inequalities around the generated phase-eight
D instruction. The common sample falls inside that instruction
on the false branch, before the later phase-zero data command. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, limit → rankLimit
open Focus.Path (state elapsed)
open Tuned (early late)

def U := token (some true)
def D := token (some false)
def suffix (xs : Line) := stream (Books.tail xs)++D
def cut (d : Nat) (xs : Line) := base d xs+8

private theorem multiple (p : Nat) (v : Bits) (r : Nat) :
    launch (p+r) v=2^p*launch r v := by rw [formula,formula,Nat.pow_add,Nat.mul_assoc]

theorem inequalities (p : Nat) (w : Bits) :
    launch p ((early++D)++w)+2^p < launch (p+18) (U++(w++D)) ∧
    launch (p+18) (U++(w++D)) < launch (p+3) ((late++D)++(w++D)) := by
  have g := Nat.two_pow_pos p
  have f : 2^p*2^39≤2^(rankLimit (p+18) (U++w)) := by
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      rw [rankLimit,List.length_append,show U.length=7 from rfl];omega)
  constructor
  · rw [←List.append_assoc U w,added (p+18) (U++w),added p (early++D),
      added (p+18) U,show rankLimit (p+18) U=rankLimit p (early++D) by
        rw [rankLimit,rankLimit,show U.length=7 from rfl,show (early++D).length=13 from rfl],
      multiple p U,show launch p (early++D)=2^p*314150373671 by
        rw [formula,show digit (early++D)+1=314150373671 by decide],
      show launch 18 U=314146816000 by decide,show digit D=1198388 by decide]
    omega
  rw [added,added,show rankLimit (p+18) U=rankLimit (p+3) (late++D) by
    rw [rankLimit,rankLimit,show U.length=7 from rfl,show (late++D).length=12 from rfl],
    multiple p U,multiple p (late++D),show launch 18 U=314146816000 by decide,
    show launch 3 (late++D)=314150373672 by decide]
  omega

end Rule30.SparseTag.Select
