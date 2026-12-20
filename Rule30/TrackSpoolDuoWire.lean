import Rule30.TrackSpoolDuoAction

/-! Wire a general two-bit triangular action using the same
physical six-row gate. Every source symbol gets an independent
one-hot panel and a 76-site action. A fixed separator reports
the final two bits and reinitializes the next strip. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q code token rotate tile adjust)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def zero : Q := ⟨false,false⟩
def gate (u : Action) := token (!u.lo) ++
  if u.lo then adjust (!u.hi true) (u.hi false) else adjust (u.hi false) (u.hi true)
def separator := Quad.terminal ++ Quad.bits "001001001100"
def segment (r : Nat) (b : Bool) := Cross.fill (tile b) r

theorem gateWidth (u : Action) : (gate u).length=76 := by
  rw [gate,List.length_append,Quad.tokenWidth]
  split <;> rw [Quad.adjustWidth]

theorem encode (u : Action) (q : Q) :
    (cross (code q) (gate u)).1=code (advance u q) := by
  rcases u with ⟨l,f⟩
  simp only [gate,Cross.join,(Quad.switch _ _).1,Quad.correct]
  rcases q with ⟨j,k⟩
  cases l <;> simp only [Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,Quad.correct]
  all_goals
    cases j <;> cases k <;> simp [advance,Quad.flip,rotate]

theorem reset (q : Q) : (cross (code q) separator).1=code zero := by
  rcases q with ⟨j,k⟩
  cases j <;> cases k <;> decide +kernel

theorem hold (q : Q) (r : Nat) (b : Bool) :
    (cross (code q) (segment r b)).1=code q := by
  induction r with
  | zero => rfl
  | succ r ih => exact Quad.combine (Quad.neutral q b) ih

theorem segmentWidth (r : Nat) (b : Bool) : (segment r b).length=304*r := by
  rw [segment,Cross.size,Quad.tileWidth]

variable {α : Type}
def field (r i : Nat) (js : List Nat) := js.flatMap (fun j => segment r (decide (i=j)))
def unit (a : Alphabet α) (r : Nat) (u : Sym α → Action) (s : Sym α) :=
  field r (a.place s) (List.range (a.B/2)) ++ gate (u s)
def width (a : Alphabet α) (r : Nat) := (304*r)*(a.B/2)+76
def strip (a : Alphabet α) (r : Nat) (u : Sym α → Action) (v : List (Sym α)) :=
  v.flatMap (unit a r u)
def next (a : Alphabet α) (r : Nat) (z : Int) := z-↑(width a r)
def finish (a : Alphabet α) (r : Nat) (z : Int) (n : Nat) := z-↑(width a r*n)
def secondAt (a : Alphabet α) (r : Nat) (z : Int) (n : Nat) := finish a r z n-53

theorem fieldWidth (r i : Nat) (js : List Nat) : (field r i js).length=304*r*js.length := by
  induction js with
  | nil => simp [field]
  | cons j js ih =>
    rw [field,List.flatMap_cons,List.length_append,segmentWidth,←field,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem fieldHold (q : Q) (r i : Nat) (js : List Nat) :
    (cross (code q) (field r i js)).1=code q := by
  induction js with
  | nil => rfl
  | cons j js ih => exact Quad.combine (hold q r (decide (i=j))) ih

variable (a : Alphabet α) (r : Nat) (u : Sym α → Action)

theorem unitWidth (s : Sym α) : (unit a r u s).length=width a r := by
  rw [unit,List.length_append,gateWidth,fieldWidth,List.length_range];rfl

theorem total (v : List (Sym α)) : (strip a r u v).length=width a r*v.length := by
  induction v with
  | nil => simp [strip]
  | cons s v ih =>
    rw [strip,List.flatMap_cons,List.length_append,unitWidth,←strip,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem act (q : Q) (s : Sym α) :
    (cross (code q) (unit a r u s)).1=code (advance (u s) q) :=
  Quad.combine (fieldHold _ _ _ _) (encode _ _)

theorem carryOut (q : Q) (v : List (Sym α)) :
    (cross (code q) (strip a r u v)).1=code (scan u q v) := by
  induction v generalizing q with
  | nil => rfl
  | cons s v ih => exact Quad.combine (act a r u q s) (ih _)

end Rule30.TrackSpool.Duo
