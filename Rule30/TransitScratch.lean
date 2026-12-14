import Rule30.TransitClassification

/-!
One extra cell is optimal for arbitrary Boolean targets on three
or more inputs. Without it the product of the last three inputs
already violates an action signature, even if lower outputs are free.
-/
namespace Rule30.Controlled.Exact
open Arithmetic

def triple (i : Nat) : Test := fun x => x i && x (i+1) && x (i+2)

theorem triple_small (i : Nat) : Small (i+3) (triple i) :=
  ((bit_small (by omega : i < i+3)).both (bit_small (by omega : i+1 < i+3))).both
    (bit_small (by omega : i+2 < i+3))

theorem triple_test (i : Nat) (x : Tape) :
    chain (i+1) 1 (fun z => !(z (i+3) ^^ triple i z)) x = x i := by
  simp only [chain,delta,triple,Transit.Integrals.flip]
  simp only [show i+1+2*0+1=i+2 by omega,
    if_pos rfl,if_neg (by omega : i ≠ i+1),if_neg (by omega : i ≠ i+2),
    if_neg (by omega : i+1 ≠ i+2),if_neg (by omega : i+2 ≠ i+1),
    if_neg (by omega : i+3 ≠ i+1),if_neg (by omega : i+3 ≠ i+2)]
  cases x i <;> cases x (i+1) <;> cases x (i+2) <;> cases x (i+3) <;> rfl

theorem no_scratch (i : Nat) (w : Transit.Word) :
    ¬ ∀ x, scan w x (i+3) = (x (i+3) ^^ triple i x) := by
  intro h
  have e : column (scan w) (i+3) = (fun z => !(z (i+3) ^^ triple i z)) := by
    funext z
    rw [column,h]
  have law (x : Tape) := recorded (i+4) w (i+1) 1 (by omega) x
  have v (x : Tape) : x i = Transit.Integrals.pascal 1 w.length := by
    have q := law x
    rwa [show i+1+2*1=i+3 by omega,e,triple_test] at q
  exact Bool.false_ne_true ((v (fun _ => false)).trans (v (fun _ => true)).symm)

/-- The very same conjunction is implementable with an intervening
cell and arbitrary initial contents at every site. -/
theorem scratch (i m : Nat) (x : Tape) (j : Nat) (lt : j < m) :
    scan ((compile (i+3) (triple i) (triple_small i)).program.word m) x j =
      if j = i+4 then x j ^^ triple i x else x j :=
  computes _ _ _ _ _ _ lt

end Rule30.Controlled.Exact
