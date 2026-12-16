import Rule30.PentaPursuitLock

/-! The whole observed suffix repeats on the physical orbit.
No condition on whether the initial literal is computable by the
observer is needed. -/
namespace Rule30.Penta.Pursuit
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board age)
open Observer (row)
set_option Elab.async false
variable {x : Row} {N R t r D : Nat} {p : CTS.Program} {w : List Bool}

def width (p : CTS.Program) := (data p).length
def period (p : CTS.Program) (w : List Bool) (r : Nat) := (board p w).P*2^r
def front (p : CTS.Program) (w : List Bool) (r D : Nat) :=
  (board p w).tap r-(D:Int)

theorem power (p : CTS.Program) (w : List Bool) :
    (board p w).P=2^(w.length+width p+5) := by
  change 2*2^((TrackOrigin.tag p w).length+2-3)*2^4=_
  rw [TrackOrigin.tag,List.length_cons,List.length_append,
    show w.length+(data p).length+1+2-3=w.length+width p by unfold width;omega,
    show w.length+width p+5=w.length+width p+1+4 by omega,Nat.pow_add 2 (w.length+width p+1) 4,Nat.pow_succ 2 (w.length+width p)]
  rw [Nat.mul_comm 2 (2^(w.length+width p))]

theorem positive (p : CTS.Program) (w : List Bool) (r : Nat) :
    0<period p w r := by
  rw [period,power];exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

theorem spacing (q : Panel) (r s : Nat) :
    q.tap (r+s)+↑s≤q.tap r := by
  induction s with
  | zero => simp
  | succ s ih =>
    have z := q.decreasing (by omega : r+s<r+(s+1))
    omega

theorem clocks (p : CTS.Program) (w : List Bool) (r i : Nat)
    (j : Int) (l : (board p w).tap r<j) :
    Ruler.frame (row p w) (period p w r*i+1) j=Ruler.frame (row p w) 1 j := by
  let q := board p w
  have a := q.periodic 0 r i j l
  rw [q.fromSeed,q.fromSeed,Nat.zero_add,Nat.mul_zero,Nat.zero_add,←Nat.mul_assoc] at a
  rw [row,TrackOrigin.literalRow]
  exact a

theorem repeatEast (p : CTS.Program) (w : List Bool) (r D R i j u : Nat)
    (k : Int) (l : front p w r D-↑R≤k) :
    let s := period p w (r+D+R+1)
    Ruler.frame (row p w) (s*i+1+u) k=Ruler.frame (row p w) (s*j+1+u) k := by
  dsimp only
  rw [Ruler.add _ _ u,Ruler.add _ _ u]
  change run _ u _=run _ u _
  apply light_cone
  intro a lo hi
  have b := spacing (board p w) r (D+R+1)
  have m : (board p w).tap (r+D+R+1)<a := by
    unfold front at l
    rw [show r+D+R+1=r+(D+R+1) by omega]
    omega
  exact (clocks _ _ _ i _ m).trans (clocks _ _ _ j _ m).symm

theorem lock (c : Cursor (row p w) N R) (g : front p w r D≤c.ray t)
    (h : period p w (r+D+R+1)*(N*c.span (front p w r D))+1≤t) :
    c.Locked t :=
  c.periodic (positive ..) g h (repeatEast p w r D R)

end Rule30.Penta.Pursuit
