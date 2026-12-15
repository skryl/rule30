import Rule30.ForwardLoomRatioSweep

/-! Moving D across an unbounded number of U tokens changes
the launch rank by a prescribed odd multiple of a power of two. -/
namespace Rule30.SparseTag.Ratio
open Depth (group arm line)
open Strike (U D)
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate

def gap (n : Nat) := 2^(84*(n+1))*(4194288*(2^(42*(n+1))-1))

variable (n : Nat)

theorem split :
    let first := inputs (group (2*(n+1)))
    let center := inputs (group n)
    let last := inputs (arm (n+1) true)
    raw n true=first++(frame U++(center++(frame D++last))) ∧
    raw n false=first++(frame D++(center++(frame U++last))) := by
  have c : group 1=[U] := rfl
  have h : group (3*(n+1))=group (2*(n+1))++([U]++group n) := by
    rw [←c,←Depth.add,←Depth.add];congr 1;omega
  have t : group (2*(n+1))=group n++([U]++group (n+1)) := by
    rw [←c,←Depth.add,←Depth.add];congr 1;omega
  constructor
  · simp [raw,Depth.raw,line,arm,h,inputs,D,Duel.tag]
  change inputs (line (2*(n+1)) (2*(n+1)) false)=_
  have e : line (2*(n+1)) (2*(n+1)) false=
      group (2*(n+1))++[D]++(group n++[U]++arm (n+1) true) := by
    rw [line,show arm (2*(n+1)) true=group (2*(n+1))++[Duel.tag true] from rfl,
      show arm (n+1) true=group (n+1)++[Duel.tag true] from rfl]
    congr 1
    rw [t];simp
  rw [e]
  simp [inputs]

private theorem trade (a p r q x t w : Nat) (h : 1≤q*t) :
    a+p*(r+q*(x+t*(w+4194288)))+1=
      a+p*(r+q*(x+t*w)+4194288)+1+p*(4194288*(q*t-1)) := by
  rw [Nat.add_right_comm _ 1, Nat.add_assoc a _ (p*(4194288*(q*t-1))),←Nat.mul_add,
    Nat.mul_add t,←Nat.add_assoc x,Nat.mul_add q,←Nat.mul_assoc q t]
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm 4194288 (q*t)]
  apply congrArg (fun z => a+p*z+1)
  omega

theorem difference : launch 0 (raw n false)=launch 0 (raw n true)+gap n := by
  have e (v : Bits) :
      digit (frame U++v)=digit (frame D++v)+4194288 := by
    rw [concatenate,concatenate,show (frame U).length=(frame D).length from rfl,
      show digit (frame U)=digit (frame D)+4194288 by decide]
    omega
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,(split n).1,(split n).2,
    concatenate (inputs (group (2*(n+1)))),concatenate (inputs (group (2*(n+1)))),
    e,concatenate (frame D),concatenate (frame D),
    concatenate (inputs (group n)),concatenate (inputs (group n)),e,
    Lift.widthIn,Lift.widthIn,Depth.count,Depth.count,show (frame D).length=14 from rfl]
  rw [gap,show 84*(n+1)=3*(14*(2*(n+1))) by omega,
    show 42*(n+1)=3*14+3*(14*n) by omega,Nat.pow_add 2 (3*14)]
  exact trade _ _ _ _ _ _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))

end Rule30.SparseTag.Ratio
