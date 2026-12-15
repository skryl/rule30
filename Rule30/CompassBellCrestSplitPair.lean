import Rule30.CompassBellCrestSplitBase

/-!
A mirrored and complemented second half restores the phase.
Each complete pass keeps a positive symbol in odd positions
and a negative symbol in even positions. Consequently the
signed difference halves, with rounding towards minus infinity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)
open Rise (weight parity)

def symbol (b : Bool) := if b then U else D
def pair : Word → Word
  | [] => []
  | b::u => symbol b++pair u++symbol (!b)

def half : Bool → Word → Word
  | _,[] => []
  | p,b::w => if p=b then b::half (!p) w else half (!p) w

theorem pass (p b : Bool) :
    Block (phase p) (phase (!p)) (symbol b) (if p=b then symbol b else []) := by
  cases p <;> cases b <;> unfold Block <;> decide +kernel

theorem mirrored (p : Bool) (u : Word) :
    Block (phase p) (phase p) (pair u) (pair (half p u)) := by
  induction u generalizing p with
  | nil => exact stay _
  | cons b u ih =>
    have e := ((pass p b).append (ih (!p))).append (pass (!p) (!b))
    rw [pair,half]
    cases p <;> cases b <;> simp only [Bool.not_false,Bool.not_true,
      Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,List.nil_append,
      List.append_nil,pair] at * <;> exact e

theorem pairSize (u : Word) : (pair u).length=36*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have e (x : Bool) : (symbol x).length=18 := by cases x <;> decide
    rw [pair,List.length_append,List.length_append,e,e,ih,List.length_cons]
    omega

theorem shorter (p : Bool) (u : Word) : (half p u).length≤u.length := by
  induction u generalizing p with
  | nil => exact Nat.le_refl _
  | cons b u ih =>
    rw [half,List.length_cons]
    specialize ih (!p)
    split
    · rw [List.length_cons];omega
    · omega

theorem halved (p : Bool) (u : Word) :
    2*weight (half p u)=weight u+↑p.toNat-↑(parity p u).toNat := by
  induction u generalizing p with
  | nil => simp [half,weight,parity]
  | cons b u ih =>
    specialize ih (!p)
    cases p <;> cases b <;> simp [weight,parity,half,List.count_cons] at * <;> omega

theorem floor (u : Word) : weight (half false u)=weight u/2 := by
  have g := halved false u
  cases t : parity false u <;> rw [t] at g <;> simp at g <;> omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
