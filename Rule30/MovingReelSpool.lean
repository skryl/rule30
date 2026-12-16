import Rule30.MovingReelNineRead

/-!
A stream of letters with empty frames on one stationary Rule 30
pin. Each frame contains a presence bit and a binary symbol number.
Every pulse gives an independent four-cell report 22 ticks later.
-/
namespace Rule30.MovingReel.Spool
open DoubleRelay.Bobbin.Track (Alphabet)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open Nine (train atPin)

variable {α : Type} (a : Alphabet α)
abbrev Frames (α : Type) := List (Option α)
def width := a.n.log2 + 2

def value : Option α → Nat → Bool
  | none,_ => false
  | some _,0 => true
  | some x,j+1 => (a.id x).testBit j

def block (x : Option α) := (List.range (width a)).map (value a x)
def bits (w : Frames α) := w.flatMap (block a)
def row (w : Frames α) := train (bits a w)
def check (z : Row) (i : Nat) (x : α) := (List.range (width a)).all
  (fun j=>atPin z (width a*i+j) 0 == value a (some x) j)
def read (z : Row) (i : Nat) := a.all.find? (check a z i)

variable {w : Frames α} {i j : Nat} {s : Option α}

theorem size (x : Option α) : (block a x).length=width a := by simp [block]

theorem span (w : Frames α) : (bits a w).length=width a*w.length := by
  induction w with
  | nil => simp [bits]
  | cons x w ih =>
    rw [bits,List.flatMap_cons,List.length_append,size,←bits,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem unique {x : α} (p : ∀j<width a,value a s j=value a (some x) j) : s=some x := by
  cases s with
  | none => exact Bool.noConfusion (p 0 (by unfold width;omega))
  | some y =>
    have small (u : α) : a.id u<2^(a.n.log2+1) := Nat.lt_trans (a.bound u) Nat.lt_log2_self
    apply congrArg some
    apply a.inj
    rw [←Nat.mod_eq_of_lt (small y),←Nat.mod_eq_of_lt (small x)]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases h : k<a.n.log2+1
    · rw [decide_eq_true h,Bool.true_and,Bool.true_and]
      exact p (k+1) (by unfold width;omega)
    rw [decide_eq_false h,Bool.false_and,Bool.false_and]

theorem atBit (w : Frames α) (i : Nat) (l : j<width a) :
    (bits a w)[width a*i+j]?=some true ↔ value a w[i]?.join j=true := by
  induction w generalizing i with
  | nil => simp [bits,value]
  | cons x w ih =>
    rw [bits,List.flatMap_cons,←bits]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [size];exact l),
        block,List.getElem?_map,List.getElem?_range l]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [size,Nat.mul_succ];omega),size,Nat.mul_succ,
        show width a*i+width a+j-width a=width a*i+j by omega,List.getElem?_cons_succ,ih]

theorem station (w : Frames α) (i : Nat) (l : j<width a) (t : Nat) (d : t<3) :
    atPin (row a w) (width a*i+j) t=value a w[i]?.join j := by
  rw [row,Bool.eq_iff_iff,Nine.allPins (w:=bits a w) (.inl rfl) _ d,atBit a w i l]

theorem checked (w : Frames α) (i : Nat) (x : α) :
    check a (row a w) i x=true ↔ w[i]?.join=some x := by
  rw [check,List.all_eq_true]
  constructor
  · intro h
    apply unique a
    intro j l
    have d := h j (List.mem_range.mpr l)
    rw [beq_iff_eq,station a w i l _ (by decide)] at d
    exact d
  intro h j l
  rw [beq_iff_eq,station a w i (List.mem_range.mp l) _ (by decide),h]

theorem readRow (w : Frames α) (i : Nat) : read a (row a w) i=w[i]?.join := by
  rw [read]
  cases g : a.all.find? (check a (row a w) i) with
  | some x => exact ((checked a w i x).mp (List.find?_some g)).symm
  | none =>
    cases e : w[i]?.join with
    | none => rfl
    | some x => exact False.elim ((List.find?_eq_none.mp g) x (a.complete x)
        ((checked a w i x).mpr e))

end Rule30.MovingReel.Spool
