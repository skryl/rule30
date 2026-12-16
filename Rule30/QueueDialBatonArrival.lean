import Rule30.QueueDialBatonSweep

/-! The relative delay is affine in the input slot index. Within each receiving visit the clock rotates the five wires in a data-independent order. -/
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

def delay (P : Tape) (j i : Nat) := start P (distance P j i)
def atBlock (P : Tape) (S j i : Nat) (d : Digit) :=
  start P (visit P S j i)+lane (delay P j i) (adjust P i) d
def received (P D : Tape) (j i : Nat) :=
  bank (resting P D) (delay P j i) (adjust P i)
def late (x : Row) (k : Nat) : Pair :=
  (run x (39*k+8) (-1-18*↑k),run x (39*k+7) (-18*↑k))

theorem slotBounds (P : Tape) (S j i : Nat) (d : Digit) :
    let k := visit P S j i
    start P k≤atBlock P S j i d ∧ atBlock P S j i d<start P (k+1) := by
  have h := bound (delay P j i) (adjust P i) d
  dsimp only [atBlock,start]
  rw [Nat.mul_succ]
  unfold Rail.width;omega

theorem physical (x : Row) (k : Nat) : Rail.tap x k=late x k := by
  rw [Rail.tap,Print.physical,late]
  unfold stepBy Recurrent.frame
  rw [Recurrent.translate,←run_add]
  congr 3 <;> omega

theorem index (P : Tape) (S j i : Nat) (d : Digit) :
    atBlock P S j i d=start P S+(delay P j i+lane (delay P j i) (adjust P i) d) := by
  unfold atBlock visit delay start;rw [Nat.mul_add,Nat.add_assoc]

theorem pin (P D : Tape) (j i : Nat) (d : Digit) :
    late (Cord.seed P D) (atBlock P D.length j i d)=
    wire (resting P D) (delay P j i) (adjust P i) d := by
  rw [←physical,index,Rail.add];rfl

theorem deliver (P A B : Tape) (z : Digit) (h : settled P B) (i : Nat)
    (g : (produced P A z)[i]?=some (some r)) :
    let D := A++z::B
    (written P D A.length)[i]?=some (received P D A.length i) ∧
    received P D A.length i=Rail.frame (some r) := by
  obtain ⟨f,e⟩ := activePair P A B z h i g
  dsimp only [received]
  rw [frame (final P _),e]
  exact ⟨f,rfl⟩

theorem placed (P A B : Tape) (z : Digit) (h : settled P B) (i : Nat)
    (g : (produced P A z)[i]?=some (some r)) (d : Digit) :
    let D := A++z::B
    let k := atBlock P D.length A.length i d
    let x := Cord.seed P D
    let b := decide (r=d)
    late x k=dual b ∧
    Cord.step (stepBy x k) (.late b)=stepBy x (k+1) ∧
    Print.phase (stepBy x (k+1))≠Print.phase (Cord.step (stepBy x k) (.late (!b))) := by
  intro D k x b
  have e : entering P D+adjust P i=r := (activePair P A B z h i g).2
  have q : late x k=dual b := by
    unfold x k b
    rw [pin,pair (final P D),e]
  refine ⟨q,?_⟩
  have l := (consumed (final P D) (delay P A.length i) (adjust P i) d).2
  rw [e] at l
  have u : k=start P D.length+(delay P A.length i+lane (delay P A.length i) (adjust P i) d) :=
    index _ _ _ _ _
  simp only [u,Nat.add_assoc (start P D.length),Print.split x (start P D.length)]
  exact l

/-- Every actual late pin in the visit repeats one member of the original
five pairs. Which member it repeats is independent of the data. -/
theorem anyPin (P A B : Tape) (z : Digit) (h : settled P B) (i : Nat)
    (g : (produced P A z)[i]?=some (some r)) (u : Nat) :
    let D := A++z::B
    let k := start P (visit P D.length A.length i)+u
    let d := (4+adjust P i-3*turn (delay P A.length i+u) : Digit).val
    late (Cord.seed P D) k=Rail.pair (Rail.frame (some r)) d := by
  intro D k d
  have e : entering P D+adjust P i=r := (activePair P A B z h i g).2
  have q : k=start P D.length+(delay P A.length i+u) := by
    unfold k visit delay start;rw [Nat.mul_add,Nat.add_assoc]
  rw [q,←physical,Rail.add]
  have f := direct (final P D) (delay P A.length i+u) (adjust P i)
  rw [e] at f
  exact f

end Rule30.Penta.Dial.Baton
