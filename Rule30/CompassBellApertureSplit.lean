import Rule30.CompassBellApertureRaw

/-!
No common delay is needed to decide the nonregular language. In
this version the two complete initial half-rows are independent.
An attempted one-way summary of either half needs at least k
different values even on the first k counts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical

open Watched (alarm)
open Watched.Control.Twelve
open Ring.Peak.Color (Count)

def compact (h : Nat) := code h (fun _ _ => 0)
def west (n : Nat) (i : Nat) := row 0 0 n false false (-↑i)
def east (m : Nat) (p q : Bool) (i : Nat) := row 0 m 0 p q (1+↑i)
def join (l r : Nat → Bool) : Row :=
  fun i => if i≤0 then l (-i).toNat else r (i-1).toNat

theorem independent (h m n : Nat) (p q : Bool) :
    (compact h).row (tape h m n p q)=join (west n) (east m p q) := by
  rw [compact,installed]
  funext i
  rw [join]
  split
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    simp only [Int.neg_neg,show (↑j:Int).toNat=j by omega,west,row,Cargo.runFrom,
      Watched.Control.Twelve.start,launchBits,Watched.Control.left]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [show (1+↑j-(1:Int)).toNat=j by omega]
  simp only [east,row,Cargo.runFrom,Watched.Control.Twelve.start,
    launchBits,Watched.Control.right]

theorem decision (h m n : Nat) (p q : Bool) :
    Reaches (source h m n p q) ↔ alarm.eventually (join (west n) (east m p q)) := by
  rw [←independent h]
  exact encoded _ _ _ _ _ _

theorem inequality (m n : Nat) :
    alarm.eventually (join (west n) (east m false false)) ↔ m≠n := by
  rw [←decision 0,verdict]
  simp

theorem west_count {S : Type} (c : Count S) (k : Nat)
    (send : (Nat → Bool) → S) (answer : S → (Nat → Bool) → Bool)
    (ok : ∀ n<k, ∀ m<k, answer (send (west n)) (east m false false)=true ↔
      alarm.eventually (join (west n) (east m false false))) :
    k≤c.size := by
  apply Triad.numbers (fun i => c.index (send (west i))) _ _ (fun i _ => c.below _)
  intro i j a b u
  have z := ok i a j b
  rw [c.distinct _ _ u,ok j b j b,inequality,inequality] at z
  omega

theorem east_count {S : Type} (c : Count S) (k : Nat)
    (send : (Nat → Bool) → S) (answer : S → (Nat → Bool) → Bool)
    (ok : ∀ m<k, ∀ n<k, answer (send (east m false false)) (west n)=true ↔
      alarm.eventually (join (west n) (east m false false))) :
    k≤c.size := by
  apply Triad.numbers (fun i => c.index (send (east i false false))) _ _ (fun i _ => c.below _)
  intro i j a b u
  have z := ok i a j b
  rw [c.distinct _ _ u,ok j b j b,inequality,inequality] at z
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical
