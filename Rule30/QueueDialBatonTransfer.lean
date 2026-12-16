import Rule30.QueueDialBatonSource

/-! The two original receiving sites are on the unshifted clock. A single diagnostic change on the sender reverses both without any further assignment. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}
open Routing Routing.Op
open Control hiding Word Live

def flipped (x : Row) (u k : Nat) :=
  run (Recurrent.toggle (run x (39*u+8)) (-1-18*↑u)) (39*(k-u)-8) (-1-18*↑k)
def editedPair (x : Row) (u k : Nat) := (flipped x u (k+65),flipped x u (k+67))

theorem cut (x : Row) (u k : Nat) (l : u<k) :
    flipped x u k=pinBit (Drive.alternate (stepBy x u)) (k-u-1) := by
  rw [literal,Drive.coordinate,flipped]
  have z := switch x u
  unfold Drive.switch at z
  rw [z,Recurrent.translate]
  congr 1 <;> omega

theorem later (x : Row) (a t : Nat) :
    socket x (a+t)=socket (stepBy x a) t := by
  rw [socket,socket,Nat.add_assoc,Nat.add_assoc,previous,previous x a]

theorem changed (x : Row) (u v t : Nat) :
    editedPair x u (u+1+v+t)=socket (stepBy (Drive.alternate (stepBy x u)) v) t := by
  rw [editedPair,cut _ _ _ (by omega),cut _ _ _ (by omega),
    show u+1+v+t+65-u-1=v+(t+65) by omega,show u+1+v+t+67-u-1=v+(t+67) by omega,
    previous,previous _ v]
  rfl

theorem exit (P A B : Tape) (b : Bool) (s₀ : entering P A=state b) (h : settled P B) :
    let x := board P (A++0::B)
    let y := stepBy x (sender P A)
    Held (stepBy x (width P (A++0::B))) entrance (state b) ∧
    Held (stepBy (Drive.alternate y) (tail P B).length) entrance (state (!b)) := by
  have f := exposure P A B
  rw [s₀] at f
  have l := f.next.finish
  have r := (Drive.feedback f).finish
  rw [remaining _ _ h] at l
  rw [complement,remaining _ _ h] at r
  intro x y
  refine ⟨?_,r⟩
  rw [←total,Print.split,Print.split]
  exact l

theorem transfer (P A B : Tape) (b : Bool) (s₀ : entering P A=state b) (h : settled P B)
    (t : Nat) (l : t%5=0) :
    let x := board P (A++0::B)
    let u := sender P A
    let k := width P (A++0::B)+t
    late x u=dual b ∧ socket x k=dual b ∧ editedPair x u k=dual (!b) := by
  obtain ⟨f,g⟩ := exit P A B b s₀ h
  intro x u k
  refine ⟨raw P A B b s₀,?_,?_⟩
  · rw [later];exact two b f t l
  unfold k u
  rw [←total,changed]
  exact two (!b) g t l

end Rule30.Penta.Dial.Baton
