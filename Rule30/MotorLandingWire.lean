import Rule30.MotorLandingChannel
import Rule30.CompassCable

/-!
The Ribbon carrier supplies the two rays required by the landing.
The cable variant permits a completely arbitrary region beyond the
remote input. The launch phases are chosen by a linear congruence.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing
open Ruler (frame same)
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Ribbon

def line (r : Int) : Row := shift (bed 0) (-r)

variable {x y : Row} {r : Int} {t k : Nat} {a b : Bool}

theorem carrier (h : Ribbon.Signal y t b) (sync : (t+1)%101=0)
    (w : ∀ i≥1, x (r+i)=y i) :
    Drive x (line r) r t b := by
  have actual (u : Nat) (i : Int) (hi : 1≤i) :
      frame x u (r+i)=frame y u i := by
    have g : ∀ i≥1, shift x r i=y i := by
      intro j hj
      rw [shift,Int.add_comm,w _ hj]
    have m := same g u i hi
    rwa [Rotor.Front.move,shift,Int.add_comm i r] at m
  have ref (u : Nat) (i : Int) : frame (line r) u (r+i)=bed u i := by
    rw [line,Rotor.Front.move,Ribbon.bed.row,shift,show r+i+ -r=i by omega]
  constructor
  · intro u hu j lo hi
    rw [show j=r+(j-r) by omega,actual _ _ (by omega),ref]
    exact h.before _ hu _ (by omega) (by omega)
  · rw [actual _ _ (by decide),h.side]
  · rw [actual _ _ (by decide),h.incoming]
  · rw [actual _ _ (by decide),actual _ _ (by decide),h.safe]
  rw [ref,ref,bed,bed,bit.same (j:=92) (by omega),bit.same (i:=1+2+11*t) (j:=93) (by omega)]
  decide

/-- The entire initial data dependency of the cable, up to its last site. -/
def Cable (x : Row) (r : Int) (k : Nat) (a : Bool) :=
  ∀ i : Int, 1≤i → i<50-Cargo.base k → x (r+i)=Cargo.patch a (i+Cargo.base k)

def address (r : Int) (k : Nat) := r+(50-Cargo.base k)

theorem read (h : Cable x r k a) (sync : (Cargo.travel k+1)%101=0) (pos : 1≤k) :
    Drive x (line r) r (Cargo.travel k) (a ^^ x (address r k)) := by
  let z := shift x (r-Cargo.base k)
  have value : z 50=(a ^^ (a ^^ x (address r k))) := by
    unfold z address
    rw [shift,show 50+(r-Cargo.base k)=r+(50-Cargo.base k) by omega]
    simp
  apply carrier (Cargo.signal value sync pos) sync
  intro i hi
  rw [shift,Cargo.send]
  split
  · exact h i hi (by omega)
  unfold z
  rw [shift,show i+Cargo.base k+(r-Cargo.base k)=r+i by omega]

theorem bare (sync : (10*k+2)%101=0) (w : ∀ i≥1, x (r+i)=Ribbon.single k b i) :
    Drive x (line r) r (1+10*k) b :=
  carrier (Ribbon.single.signal sync b) (by omega) w

end Rule30.Quick.Seven.Library.Steer.Motor.Landing
