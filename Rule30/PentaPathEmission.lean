import Rule30.PentaPathWire

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

theorem emission (c p : CTS.Program) (w : Word) (n : Nat) :
    headDate c p w n=quantum c w n*slot p w n+1 := by
  have e := Observer.ready c p w n
  rw [headDate,opened,e.1,formula,skip,rate,rank,Nat.pow_succ]
  rw [Nat.mul_assoc (board c w).P (2^(3*n)*2),Nat.mul_assoc (2^(3*n)) 2,←amount]
  have f : ∀a b d:Nat, a*(b*(d+1))+1+a*(b*3)=a*(b*(d+4))+1 := by
    intro a b d
    rw [show d+4=d+1+3 by omega, Nat.mul_add b (d+1) 3,Nat.mul_add a (b*(d+1)) (b*3)]
    omega
  rw [if_neg (by decide : ¬false=true),show 2^(3*n)+2^(3*n)*2=2^(3*n)*3 by omega]
  exact f _ _ _

theorem raw (c p : CTS.Program) (w : Word) (n : Nat) :
    Observer.bit c p w n=decide (slot p w n%2=1) := by
  rw [Observer.bit,headSite,←rank,located,emission]
  exact carrier ..

def threshold (c p : CTS.Program) (w : Word) :=
  width c w+3*w.length+3*Retry.Sparse.largest p+10

def level (c p : CTS.Program) (w : Word) (n : Nat) := threshold c p w+depth c w n

theorem budget (c p : CTS.Program) (w : Word) (n : Nat) :
    exponent c w n+(3*(line p w n).length+3)+1≤level c p w n*level c p w n := by
  have h : (line p w n).length≤w.length+n*Retry.Sparse.largest p := Retry.Sparse.growth p w n
  have a := deep c w n
  let z := level c p w n
  have nn : n≤z := by unfold z level;unfold rank at a;omega
  have pos : 1≤z := by unfold z level;omega
  have e : threshold c p w≤z := Nat.le_add_right ..
  unfold threshold at e
  have f := Nat.mul_le_mul_left z e
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm z 3 (Retry.Sparse.largest p)] at f
  have g := Nat.le_mul_of_pos_left (width c w+3*w.length) pos
  rw [Nat.mul_add] at g
  have d := Nat.mul_le_mul_right (Retry.Sparse.largest p) nn
  change exponent c w n+(3*(line p w n).length+3)+1≤z*z
  unfold exponent rank at *
  omega

theorem before (c p : CTS.Program) (w : Word) (n : Nat) :
    headDate c p w n < begin (level c p w n) := by
  let a := 3*(line p w n).length
  have l : slot p w n+1<2^(a+3) := by
    have h : body (line p w n)<2^a := bounded _
    have g := Nat.two_pow_pos a
    rw [Nat.pow_add]
    unfold slot
    omega
  have b := Nat.pow_le_pow_right (by decide : 0<2) (budget c p w n)
  rw [Nat.pow_add,Nat.pow_add] at b
  have m := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos (exponent c w n))
  have y := Nat.two_pow_pos (exponent c w n)
  rw [Nat.mul_add,Nat.mul_one] at m
  unfold a at m
  rw [emission,quantum,begin]
  omega

end Rule30.Penta.Path
