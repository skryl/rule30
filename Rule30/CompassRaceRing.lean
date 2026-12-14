import Rule30.CompassRaceStation

/-!
Five stationary gates. The observer receives no tap position or
prior queue symbols. At launch it only needs the pulse spacing,
which multiplies by sixteen after each command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Pulse (Word)
open HeadPilot (q)
open Ring (row body scale digit)

def five : List Nat := [1,3,5,7,9]

def ring (x : Row) (u b : Nat) :=
  Contest Beam.trigger x 6 (-2) u five b

def distance (b : Bool) (w : Word) := 15-digit b w.head?

theorem candidates : ∀ n∈five, 0<n ∧ n<2^4 := by
  simp only [five,List.mem_cons,List.not_mem_nil,or_false]
  intro n h
  omega

theorem entry (b : Bool) (w : Word) : distance b w∈five := by
  unfold distance
  generalize w.head?=v
  cases v with
  | none => cases b <;> decide
  | some c => cases b <;> cases c <;> decide

theorem spacing (j : Nat) : unit q (4*j)=32*scale j := by rfl

theorem ringWin (j : Nat) (b : Bool) (w : Word) :
    let x := row j (b::w)
    let u := 32*scale j
    ring x u (distance b w) ∧ Ready x (-2) u five (u*(distance b w+16)) := by
  have e : body (b::w)+1+distance b w=2^4*(2*(body w/2)+1) := by
    have a := (Ring.shape w).2
    have v := Ring.digits b w.head?
    rw [body,distance];omega
  rw [show (32:Nat)*scale j=unit q (4*j) from (spacing j).symm]
  dsimp only [ring]
  rw [starts (ringGate j (b::w))]
  exact wins (k:=4*j) (pilot _) candidates (entry ..) e

theorem ringOnly (j : Nat) (b : Bool) (w : Word) (m : Nat) :
    ring (row j (b::w)) (32*scale j) m ↔ m=distance b w := by
  constructor
  · intro p
    have f := starts (ringGate j (b::w)) (-2) (32*scale j) five
    exact determined ((f _).mp p) ((f _).mp (ringWin ..).1)
  rintro rfl
  exact (ringWin ..).1

def ringPop (x : Row) (j t : Nat) :=
  x 2=false ∧ ∃ b, ring x (32*scale j) b ∧ t=scale j*b

theorem ringPopExact (j : Nat) (w : Word) (t : Nat) :
    ringPop (row j w) j t ↔ Ring.Pop (row j w) j t := by
  cases w with
  | nil =>
    simp only [ringPop,Ring.empty,List.isEmpty_nil,Bool.true_eq_false,false_and]
    exact iff_of_false id (Ring.noPop j j t)
  | cons b w =>
    simp only [ringPop,Ring.empty,List.isEmpty_cons,true_and,ringOnly,exists_eq_left]
    constructor
    · rintro rfl;exact Ring.pop ..
    exact fun g => (Ring.unique g (Ring.pop ..)).2

theorem ringInTime (j : Nat) (b : Bool) (w : Word) :
    Ready (row j (b::w)) (-2) (32*scale j) five (32*Ring.skip j b w+32*scale (j+1)) := by
  have z := (ringWin j b w).2
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc 32 _ 16,←Ring.stepScale] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Race
