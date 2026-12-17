import Rule30.BobbinLogicDialRoute

/-! Exactly one of the five pins fires. Their combined trace is the same
for all data, so independent output columns can be concatenated. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open Drift (Sends flat)
set_option Elab.async false

abbrev Column := Digit → Digit

def before (p a : Digit) : Bool := decide (p < a)
def after (p a : Digit) : Bool := decide (p ≤ a)
def reply (p a r : Digit) : Tape := if p = a then [r] else []

theorem pin_ok (N : Nat) (a r : Digit) :
    Sends (scanPath (before (phase N) a)) (material N (pin a r))
      (scanPath (after (phase N) a)) (reply (phase N) a r) := by
  by_cases h : phase N = a
  · subst a
    simp only [before,after,Fin.lt_irrefl,Fin.le_refl,decide_false,decide_true,
      reply,if_pos]
    exact hit_ok _ _
  have g : ∀ p d : Digit, p ≠ d → after p d = before p d := by decide
  rw [g _ _ h,reply,if_neg h]
  exact miss_ok _ _ _ _ h

def row (v : Column) :=
  Form.join (.join (.join (.join (pin 0 (v 0)) (pin 1 (v 1))) (pin 2 (v 2)))
    (pin 3 (v 3))) (pin 4 (v 4))

theorem replies (v : Column) (p : Digit) :
    reply p 0 (v 0) ++ reply p 1 (v 1) ++ reply p 2 (v 2) ++ reply p 3 (v 3) ++
      reply p 4 (v 4) = [v p] := by
  have h : ∀ p : Digit, p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by decide
  rcases h p with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem row_ok (v : Column) (N : Nat) :
    Sends (scanPath false) (material N (row v)) (scanPath true) [v (phase N)] := by
  have a := pin_ok N 0 (v 0)
  have b := pin_ok N 1 (v 1)
  have c := pin_ok N 2 (v 2)
  have d := pin_ok N 3 (v 3)
  have e := pin_ok N 4 (v 4)
  rw [show ∀ p : Digit, before p 0 = false by decide] at a
  rw [show ∀ p : Digit, before p 1 = after p 0 by decide] at b
  rw [show ∀ p : Digit, before p 2 = after p 1 by decide] at c
  rw [show ∀ p : Digit, before p 3 = after p 2 by decide] at d
  rw [show ∀ p : Digit, before p 4 = after p 3 by decide,
    show ∀ p : Digit, after p 4 = true by decide] at e
  rw [←replies]
  exact (((a.join b).join c).join d).join e

def column (v : Column) := enclose (scanPath false) (scanPath true) [] [] (row v)

theorem column_ok (v : Column) (N : Nat) :
    Sends (flat 31) (material N (column v)) (flat 31) [v (phase N)] :=
  enclose_ok rfl (row_ok v N) [] []

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
