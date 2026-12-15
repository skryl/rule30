import Rule30.CompassBellCrestRiseSignal

/-!
At one fixed input length the same register can make its first
report on any selected generated pass through an arbitrarily
large depth. A balanced tape of that length grows forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Watched (alarm)

variable {w : Word} {d : Nat}

theorem quiet (h : w.count true=w.count false) (d : Nat) :
    Ready w d ∧ ¬target.reports (current w d) ∧
      3*(2^d*w.length)+6≤(Plan.erase (current w d).cells).length ∧
      ¬alarm.eventually (row w) := by
  have e (i : Nat) : Dial.Equal (table w) i := by rw [Dial.Equal,tested,operands,h]
  have g : Ready w d := before.mp (fun i _ => e i)
  exact ⟨g,(compare g).mp (e d),(growing g).1,fun t => (verdict _).mp t h⟩

theorem late (h : w.count true=w.count false+2^d) : FirstPass w d := by
  apply first.mp
  constructor
  · intro i l
    simp only [Dial.Equal,tested,operands,h]
    have m := Nat.testBit_mod_two_pow (w.count false+2^d) d i
    rw [Nat.add_mod_right] at m
    simpa [Nat.testBit_mod_two_pow,l] using m.symm
  rw [Dial.Equal,tested,operands,h]
  simp only [Nat.testBit_to_div_mod]
  rw [Nat.add_div_right _ (Nat.pow_pos (by decide))]
  intro e
  have g := (Bool.eq_iff_iff.mp e)
  rw [decide_eq_true_eq,decide_eq_true_eq] at g
  omega

def pair (n m : Nat) := List.replicate n true ++ List.replicate m false

theorem counts (n m : Nat) : (pair n m).count true=n ∧ (pair n m).count false=m := by
  simp [pair,List.count_replicate]

theorem sizePair (n m : Nat) : (pair n m).length=n+m := by simp [pair]

def moved (n d : Nat) := pair (n+2^d) (n-2^d)

theorem range (n d : Nat) (h : 2^d≤n) :
    (moved n d).length=2*n ∧ (pair n n).length=2*n ∧
    FirstPass (moved n d) (d+1) ∧
    Watched.Control.First (row (moved n d)) (400*(d+1)+301) ∧
    ¬alarm.eventually (row (pair n n)) := by
  have g : FirstPass (moved n d) (d+1) := by
    apply late
    rw [moved,(counts _ _).1,(counts _ _).2,Nat.pow_succ];omega
  refine ⟨by rw [moved,sizePair];omega,by rw [sizePair];omega,g,signal g,?_⟩
  exact (quiet ((counts n n).1.trans (counts n n).2.symm) 0).2.2.2

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
