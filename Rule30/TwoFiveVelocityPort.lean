import Rule30.TwoFiveVelocityResidue

/-! At lengths congruent to two modulo four, the elapsed pass
count changes the high bit while leaving a true guard. Thus
a branch-dependent working time yields a new guarded bit. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer (value pair)
open Ruler (frame)
open Routing.Op (Pins)

/-- Two additional cells load the initial adjacent register. -/
def socket (d : Fin 4) :=
  FromRay.install (control false true false) (-7567) 680 (shift (pair d) 184)
def Fitted (x : Row) (d : Fin 4) := Pins x 7569 (socket d)

def endTime (n : Nat) := 6602+129280*n
def endSite (n : Nat) : Int := -967+129280*n

def exit (x : Row) (n : Nat) :=
  Guarded.after x (endTime n) 7569

variable {x : Row} {n i : Nat} {d : Fin 4}

theorem Fitted.tap (a : Fitted x d) : Tap x false true false := by
  intro j lo hi
  rw [a _ (by omega) hi,socket,FromRay.high _ _ _ _ _ (by omega)]

theorem Fitted.opening (a : Fitted x d) : value (inlet x)=d.val := by
  have eq (j : Int) (lo : 182≤j) (hi : j<184) : inlet x j=pair d j := by
    have same : inlet x j=frame (socket d) 680 (j+ -7751) := by
      rw [inlet,Rotor.Front.move,shift]
      apply light_cone
      intro k bot top
      exact a _ (by omega) (by omega)
    rw [same,socket,FromRay.low _ _ _ _ _ (by omega),shift,
      show j+ -7751- -7567+184=j by omega]
  have bits (k : Fin 4) : value (pair k)=k.val := by decide +revert
  rw [value,eq _ (by decide) (by decide),eq _ (by decide) (by decide)]
  exact bits d

theorem Fitted.clock (a : Fitted x d) (r : Record (size n) x) (hi : i≤n) :
    let y := frame (inlet x) (129280*i)
    value y=(d.val+3*i)%4 ∧ value (frame y 5922)=(d.val+3*i+(decide (i=n)).toNat)%4 := by
  have u := a.tap.residue r hi
  rwa [a.opening] at u

theorem exit.actual (x : Row) (n : Nat) (j : Int) :
    exit x n j=run x (endTime n) (endSite n+j) := by
  rw [exit,Guarded.after,shift,frame]
  congr 1
  unfold endTime endSite
  omega

theorem exit.eq (x : Row) (n : Nat) (j : Int) :
    exit x n j=frame (frame (inlet x) (129280*n)) 5922 (182+j) := by
  rw [exit,Guarded.after,←Ruler.add,inlet,←Ruler.add,Rotor.Front.move,shift,shift,
    show (182:Int)+j+ -7751=j+ -↑(7569:Nat) by omega,
    show 680+(129280*n+5922)=endTime n by unfold endTime;omega]

theorem Fitted.result (a : Fitted x d) (r : Record (size n) x) :
    DoubleTape.Direction.rawPair (exit x n 1) (exit x n 0)=(d.val+3*n+1)%4 := by
  have h := (a.clock r (Nat.le_refl _)).2
  rw [decide_eq_true rfl] at h
  rw [exit.eq,exit.eq]
  exact h

theorem Fitted.bit (a : Fitted x 2) (r : Record (size n) x) (even : n%2=0) :
    exit x n 0=decide (n%4=0) ∧ exit x n 1=true := by
  have h := a.result r
  change (exit x n 1).toNat+2*(exit x n 0).toNat=(2+3*n+1)%4 at h
  cases u : exit x n 0 <;> cases v : exit x n 1 <;>
    simp [u,v] at h ⊢ <;> omega

end Rule30.Two.Feedback.Five.Arrival
