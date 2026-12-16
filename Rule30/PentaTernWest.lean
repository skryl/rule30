import Rule30.PentaTernStable

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

/-- The unrestricted western stream. Any particular cell uses a
finite computation, but there is no bound on how many cells are
installed. Its western tail has no periodicity guarantee. -/
def west (p : Program Q) (S : List (Label Q)) (s : Two.Config Q) (east : Row) : Row :=
  fun i => prepared p S s (-i).toNat east i

theorem tickPos (p : Program Q) (S : List (Label Q)) : 0<ticks p S :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (checkBound _ _)

theorem wide (p : Program Q) (S : List (Label Q)) (n : Nat) : n≤ticks p S*n :=
  Nat.le_mul_of_pos_left n (tickPos _ _)

theorem agrees (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (east : Row) (n : Nat) (i : Int) (l : -57*↑(ticks p S*n)≤i) :
    west p S s east i=prepared p S s n east i := by
  rcases Nat.le_total n (-i).toNat with h|h
  · exact (stable p S s east _ _ h i l).symm
  have := wide p S (-i).toNat
  exact stable p S s east _ _ h i (by omega)

theorem eastFree (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (east : Row) (i : Int) (l : 7<i) : west p S s east i=east i :=
  presetEast _ _ _ l


variable (p : Program Q) (S : List (Label Q)) (s : Two.Config Q) (east : Row)
variable {k n : Nat}

theorem pinAgree (l : k<ticks p S*n) :
    pin (west p S s east) k=pin (prepared p S s n east) k := by
  apply light_cone
  intro i a _
  apply agrees
  omega

theorem lampAgree (l : k<ticks p S*n) :
    lamp (west p S s east) k=lamp (prepared p S s n east) k := by
  apply light_cone
  intro i a _
  apply agrees
  omega

theorem holdsAgree (l : k≤ticks p S*n) (t : Digit) :
    holds (west p S s east) k t ↔ holds (prepared p S s n east) k t := by
  have e (j : Nat) :
      frame (west p S s east) k (0+j)=frame (prepared p S s n east) k (0+j) := by
    apply light_cone
    intro i a _
    apply agrees
    omega
  simp only [holds,Packet.Has,e]


end Rule30.Penta.Tern
