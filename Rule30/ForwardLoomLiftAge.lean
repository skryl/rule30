import Rule30.ForwardLoomLiftDecode

/-! Both branch choices share one strobe. Its two sums read
literal positions, once at full spacing and once at unit spacing.
There is no evaluation of any of the intervening passes. -/
namespace Rule30.SparseTag.Lift
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Focus.Path (state elapsed seed)
open Books (line tail payload)
open Depth (group)

variable (d : Nat) (xs : Line)

def gap := Depth.gap (2^d-1)

def age := 2^(address d xs)*(2343+2^12*Record.weights 21 Record.last (tail xs))-
    (Record.weights 42 Record.first (raise d (line xs true))+1)

theorem fixed : age d xs=launch (address d xs) (payload xs true)-launch 0 (raw d xs true) := by
  rw [age,formula,formula,raw,(Record.packed _).1,payload,if_pos rfl,List.append_nil,
    show true::false::false::false::stream (tail xs)=[true,false,false,false]++stream (tail xs)
      from rfl,concatenate,(Record.packed _).2]
  change _=2^(address d xs)*(2342+2^12*Record.weights 21 Record.last (tail xs)+1)-
    2^0*(Record.weights 42 Record.first (raise d (line xs true))+1)
  rw [show 2342+2^12*Record.weights 21 Record.last (tail xs)+1=
    2343+2^12*Record.weights 21 Record.last (tail xs) by omega]
  omega

theorem difference :
    launch 0 (raw d xs true)=launch 0 (raw d xs false)+gap d := by
  have g (w : Bits) :
      digit (frame (Duel.tag true)++w)=digit (frame (Duel.tag false)++w)+Tuned.gap := by
    rw [concatenate,concatenate,
      show (frame (Duel.tag true)).length=(frame (Duel.tag false)).length from rfl,
      show digit (frame (Duel.tag true))=digit (frame (Duel.tag false))+Tuned.gap by decide]
    omega
  rw [split,split,added,added,g,gap,Depth.gap,Rotor.Front.Pair.Compass.Queue.limit,
    widthIn,Depth.count,show 0+3*(14*(2^d-1))=42*(2^d-1) by omega,Nat.mul_add]
  omega

theorem lower : size d xs≤joint d xs ∧ 42*(2^d-1)+31≤3*joint d xs ∧
    joint d xs≤2*size d xs := by
  have a : 2^d≤2^d*(xs.length+2) := Nat.le_mul_of_pos_right _ (by omega)
  have := Nat.two_pow_pos d
  unfold joint command size
  omega

theorem ageEq : age d xs=elapsed program (raw d xs true) (index d xs) := by
  rw [fixed,elapsed,generated]
  rfl

theorem arrival :
    launch 0 (raw d xs true)+age d xs=launch (address d xs) (payload xs true) := by
  have h := (Focus.Path.reaches (p:=program) (path d xs true).live).2
  rw [generated] at h
  rw [ageEq]
  exact h

end Rule30.SparseTag.Lift
