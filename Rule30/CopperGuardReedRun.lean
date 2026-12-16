import Rule30.CopperGuardReed

/-! A literal waiting invariant across any number of eleven-tick
tests, and a first spatial alarm iff a four-bit input equals eight. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000


def start (n : Nat) : Int := 3+13*↑n
def test (x : Row) (b : Int) (j : Nat) := fires (run x (11*j)) b
def onset (x : Row) (b : Int) (k : Nat) := test x b k ∧ ∀j<k,¬test x b j

variable {x : Row} {b : Int} {n k t : Nat}

theorem retain (g : Rest x b) (h : ∀j<k,¬test x b j) : Rest (run x (11*k)) b := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact reset (ih (fun j l => h j (by omega))) (h k (by omega))

theorem clear (g : Rest x (start n)) (l : t≤11) : ¬lit (run x t) := by
  have v : fires x (start n) ↔ decide (input x (start n)=8)=true := by
    rw [decide_eq_true_eq,fires]
  exact (transit g v l).1.quiet (by unfold start;omega) (by unfold start;omega)

theorem reject (g : Rest x (start n)) (v : ∀j<t/11,¬test x (start n) j) :
    ¬lit (run x t) := by
  have q := clear (retain g v) (t:=t%11) (by omega)
  rwa [←run_add,show 11*(t/11)+t%11=t by omega] at q

theorem answer (g : Rest x (start n)) (v : fires x (start n)) :
    first x (16+26*n) := by
  have d := (launch (n:=n) g v).signal (by unfold flightTime;omega)
  have e := d.shift (fun i l => clear g (by omega))
  rwa [show 11+(flightTime n-13)=16+26*n by unfold flightTime;omega] at e

theorem report (g : Rest x (start n)) (v : onset x (start n) k) :
    first x (11*k+(16+26*n)) :=
  (answer (retain g v.2) v.1).shift (fun i l => reject g (fun j u => v.2 j (by omega)))

theorem earliest (h : ∃k,test x b k) : ∃k,onset x b k := by
  obtain ⟨k,v⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases f : ∃j,j<k ∧ test x b j
    · obtain ⟨j,u,e⟩ := f
      exact ih j u e
    exact ⟨k,v,fun j u y => f ⟨j,u,y⟩⟩

theorem alarm (g : Rest x (start n)) : rings x ↔ ∃k,test x (start n) k := by
  constructor
  · rintro ⟨t,f⟩
    apply Classical.byContradiction
    intro q
    exact reject g (fun j _ u => q ⟨j,u⟩) f
  intro v
  obtain ⟨k,e⟩ := earliest v
  exact (report g e).rings

end Rule30.Copper.GuardReed
