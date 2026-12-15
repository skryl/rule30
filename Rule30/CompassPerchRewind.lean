import Rule30.CompassPerchFinal

/-!
A period-155 wall propagates back through any two ticks, losing
29 rays. Two artificial input bits let the ordinary inverse rail
carry arbitrary actual boundary pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Ruler (frame)
open Queue.Tower (Tail)
open Watched.Control (push pairs shove)

private def digit (x : Row) (j : Int) (i : Nat) :=
  (x (j-↑i),x (j-↑i+1))

private theorem recover (x : Row) (j : Int) (i : Nat) :
    digit x j (i+1)=push (Rule30.step x (j-↑i)) (digit x j i) := by
  simp only [digit,push,Rule30.step,localRule,Int.natCast_add,Int.natCast_one,
    ←Int.sub_sub,Int.sub_add_cancel,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private def command (x : Row) (j : Int) := x (j+1) ^^ x (j+2)

private def forced (x : Row) (j : Int) : Nat → Bool
  | 0 => Rule30.step x (j+1) ^^ command x j
  | 1 => localRule (Rule30.step x j) (Rule30.step x (j+1)) (command x j)
  | i+2 => Rule30.step (Rule30.step x) (j-↑i)

private theorem first (x : Row) (j : Int) (i : Nat) :
    pairs (forced x j) (command x j,false) (i+2)=digit (Rule30.step x) j i := by
  induction i with
  | zero =>
    simp [pairs,forced,push,digit,localRule,Bool.xor_assoc]
  | succ i ih =>
    rw [Nat.succ_add,pairs,ih,forced,recover]

private theorem second (x : Row) (j : Int) (i : Nat) :
    pairs (shove (forced x j) (command x j)) (x (j+2),false) (i+2)=digit x j i := by
  induction i with
  | zero =>
    simp [pairs,forced,push,digit,shove,command,Rule30.step,localRule,Bool.xor_assoc,
      show j+1+1=j+2 by omega]
  | succ i ih =>
    rw [Nat.succ_add,pairs,ih,recover]
    rw [show shove (forced x j) (command x j) (i+2)=Rule30.step x (j-↑i)
        from congrArg Prod.fst (first x j i)]

theorem backward {x : Row} {b : Int} (h : Tail (frame x 2) b) :
    Tail x (b-29) := by
  let j := b+2
  have v (i : Nat) : forced x j (i+2)=Watched.Control.ground 0 i := by
    rw [forced,show j-↑i=b-↑i+↑(2:Nat) by unfold j;omega]
    exact h i
  intro i
  have e := Watched.Control.two v (x (j+2)) (command x j) i
  rw [shove,second,digit] at e
  rwa [show b-29-↑i=j-↑(i+31:Nat) by unfold j;omega]

theorem rewind {x : Row} {b : Int} {n : Nat} (h : Tail (frame x (2*n)) b) :
    Tail x (b-29*↑n) := by
  induction n generalizing b with
  | zero => simpa [Ruler.origin] using h
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add] at h
    simpa only [show b-29*↑(n+1:Nat)=b-29-29*↑n by omega] using ih (backward h)

end Rule30.Rotor.Front.Pair.Compass.Perch
