import Rule30.MovingReelNeedleStep

/-!
An explicit bound for a complete one-bank instruction.
The reader uses the same even phase for all program labels.
-/
namespace Rule30.MovingReel.Needle
open Spool (Frames select archive finish output install)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)

variable {Q : Type} {m n i : Nat}

def budget (n : Nat) := 6*n+4

theorem short (op : Two.Instr Q) (a : Glyph Q) : (spelling op a).length≤4 := by
  cases op <;> cases a <;> simp [spelling,slot]

theorem space (p : Q → Two.Instr Q) (w : List (Glyph Q)) :
    (finish (archive w++route p w)).length≤budget w.length := by
  rw [finish,List.length_append,List.length_map,List.length_append,Spool.arity,budget,route]
  cases current w with
  | none => simp;omega
  | some q =>
    have h := Spool.sum _ (short (p q)) w
    dsimp only [List.length_cons,List.length_nil]
    omega

variable (p : Fin m → Two.Instr (Fin m))
variable {v w : List (Glyph (Fin m))}

def row (w : List (Glyph (Fin m))) := install (alphabet m) w (route p w)

theorem finite (w : List (Glyph (Fin m))) (j : Int)
    (l : j<Spool.edge (Spool.alphabet (alphabet m)) (budget w.length) ∨ -17<j) :
    row p w j=bit (246+j) := by
  apply Spool.finite
  have h := Nat.mul_le_mul_left (Spool.width (Spool.alphabet (alphabet m))) (space p w)
  unfold Spool.edge at *
  omega

theorem input (w : List (Glyph (Fin m))) (l : i≤w.length) :
    Spool.read (Spool.alphabet (alphabet m)) (row p w) (2*i+1)=(w[i]?).map some :=
  Spool.old _ w _ l

theorem injective (e : row p v=row p w) : v=w := by
  have h (i : Nat) (l : i≤v.length) (r : i≤w.length) : (v[i]?).map some=(w[i]?).map some := by
    rw [←input p v l,←input p w r,e]
  have d : v.length=w.length := by
    by_cases a : v.length<w.length
    · have g := h _ (Nat.le_refl _) (Nat.le_of_lt a)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem a] at g
      contradiction
    by_cases b : w.length<v.length
    · have g := h _ (Nat.le_of_lt b) (Nat.le_refl _)
      rw [List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_getElem b] at g
      contradiction
    omega
  apply List.ext_getElem d
  intro i l r
  have g := h i (Nat.le_of_lt l) (Nat.le_of_lt r)
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem r] at g
  exact Option.some.inj (Option.some.inj g)

theorem source {s t : Two.Config (Fin m)} (h : row p (word s)=row p (word t)) : s=t :=
  Option.some.inj ((decode s).symm.trans ((congrArg read (injective p h)).trans (decode t)))

theorem scheduled (l : budget w.length≤n) :
    output (alphabet m) (row p w) n=(select false (route p w)).map some++[none] :=
  Spool.enough _ _ _ (Nat.le_trans (space p w) l)

variable (s : Two.Config (Fin m))

theorem successor (a : ¬Two.stopped p s) (l : budget (word s).length≤n) :
    output (alphabet m) (row p (word s)) n=(word (Two.step p s)).map some++[none] := by
  rw [scheduled p l,live p s a]

theorem ended (a : Two.stopped p s) (l : budget (word s).length≤n) :
    output (alphabet m) (row p (word s)) n=[none] := by
  rw [scheduled p l,stop p s a];rfl

theorem accepts : Spool.accepts (alphabet m) (row p (word s)) ↔ Two.stopped p s :=
  (Spool.verdict ..).trans (empty p s)

end Rule30.MovingReel.Needle
