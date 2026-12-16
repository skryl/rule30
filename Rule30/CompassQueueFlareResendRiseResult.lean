import Rule30.CompassQueueFlareResendRiseRecognize

/-! If the present gate neither opens nor shields in the first seven visits, the orbit builds the next resting entrance by tick 40. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise

open Center (word_bit)
open Center.Reverse (word short)
open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
set_option Elab.async false
variable {x : Row} {a : Int} {j k n t u : Nat}

def sealedAt (x : Row) (n j : Nat) :=
  Rounds.Protected (run x (11*j+9)) (n+1) 10

def nextAt (x : Row) (n t : Nat) := Rest (run x t) (site (n+1))

def Neutral (x : Row) (n : Nat) :=
  ∀ j≤6, ¬opened x (site n) j ∧ ¬sealedAt x n j

theorem Neutral.stage (u : Neutral x n) (h : Rest x (site n)) (l : t≤75) :
    Stage (run x t) (site n) t :=
  Rise.stage h (fun i e d => (u i (by omega)).1 d.1)

theorem Neutral.wait (u : Neutral x n) (h : Rest x (site n))
    (l : t≤75) (p : t%11=9) : ¬ok (run x t) (site n) stop := by
  intro z
  have q := stopMatch (u.stage h l) p z
  have ⟨e,g⟩ := u (t/11) (by omega)
  rw [opened,show 11*(t/11)+9=t by omega] at e
  rw [sealedAt,show 11*(t/11)+9=t by omega] at g
  exact q.elim e g

theorem higher (w : Stage (run x t) (site n) t)
    (p : t=29 ∨ t=40) (b : ok (run x t) (site n) upper) : nextAt x n t := by
  rw [nextAt,show site (n+1)=site n+13 by unfold site;omega]
  exact upperMatch w (by omega) b

theorem advance (h : Rest x (site n)) (u : Neutral x n) :
    nextAt x n 29 ∨ nextAt x n 40 := by
  apply Classical.byContradiction
  intro e
  have a (i : Nat) (l : i≤75) : ok (run x i) (site n) (test (75-i)) := by
    induction i with
    | zero => exact initial h
    | succ i ih =>
      have q := ih (by omega)
      have w := u.stage h (t:=i) (by omega)
      rw [show 75-i=74-i+1 by omega,test,show 74-(74-i)=i by omega,backward] at q
      rw [show 75-(i+1)=74-i by omega]
      apply legal w
      by_cases p : i%11=9
      · rw [if_pos p,ok,Nat.testBit_or,Bool.or_eq_true] at q
        exact q.resolve_left (u.wait h (by omega) p)
      rw [if_neg p] at q
      by_cases v : i=29 ∨ i=40
      · rw [if_pos v,ok,Nat.testBit_or,Bool.or_eq_true] at q
        apply q.resolve_left
        intro y
        have z := higher w v y
        rcases v with rfl|rfl
        · exact e (.inl z)
        exact e (.inr z)
      rwa [if_neg v] at q
  exact u.wait h (t:=75) (by decide) (by decide) (a 75 (by decide))

theorem casesOfRest (h : Rest x (site n)) :
    (∃ j≤6, opened x (site n) j) ∨
    (∃ j≤6, sealedAt x n j) ∨
    nextAt x n 29 ∨ nextAt x n 40 := by
  by_cases v : ∃ j≤6, opened x (site n) j
  · exact .inl v
  by_cases r : ∃ j≤6, sealedAt x n j
  · exact .inr (.inl r)
  exact .inr (.inr (advance h (fun j l =>
    ⟨fun p => v ⟨j,l,p⟩,fun p => r ⟨j,l,p⟩⟩)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise
