import Rule30.BobbinWeft

/-! A three-state register with its own growing unary history. X
prints P, P prints Z, and Z prints Y and X. Y keeps printing Y.
The two trailing Y blocks separate the physical read positions. -/
namespace Rule30.ForwardLoom.Bobbin.Trit
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps joined stable)
set_option Elab.async false

abbrev Digit := Fin 3
abbrev Tape := List Digit
def clock (n : Nat) : Digit := ⟨n%3,by omega⟩
def carry (s : Digit) : Nat := (s.val+1)/3
def glyph (d : Digit) := [X,P,Z][d.val]!
def guard := Y++Y
def tail (d s : Digit) := copies Y ((d.val+s.val)/3)++(glyph (d+s)++guard)
def slot (d : Digit) (n : Nat) := copies Y (n/3)++tail d (clock n)
def layer (v : Tape) (n : Nat) := v.flatMap (fun d => slot d n)

theorem clockNext (n : Nat) : clock (n+1)=clock n+1 := by
  apply Fin.ext
  change (n+1)%3=(n%3+1)%3
  omega

theorem nextCount (n : Nat) : (n+1)/3=n/3+carry (clock n) := by
  change (n+1)/3=n/3+(n%3+1)/3
  omega

theorem blanks (a b : Nat) : copies Y (a+b)=copies Y a++copies Y b := by
  induction b with
  | zero => rw [Nat.add_zero,show copies Y 0=[] from rfl,List.append_nil]
  | succ b ih => rw [Nat.add_succ,copies.back,copies.back,ih,List.append_assoc]

theorem turns (d s : Digit) : Maps (tail d s) (copies Y (carry s)++tail d (s+1)) := by
  unfold Maps
  decide +revert

theorem shift (d : Digit) (n : Nat) : Maps (slot d n) (slot d (n+1)) := by
  rw [slot,slot,clockNext,nextCount,blanks,List.append_assoc]
  exact joined (stable _) (turns _ _)

theorem transfer (v : Tape) (n : Nat) : Maps (layer v n) (layer v (n+1)) := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons d v ih => exact joined (shift _ _) ih

theorem checkpoints (d : Digit) : tail d 0=glyph d++guard := by decide +revert

theorem slotWidth (d : Digit) (n : Nat) : (slot d n).length=5*((d.val+n)/3+3) := by
  have u (a s : Digit) : (tail a s).length=5*((a.val+s.val)/3+3) := by decide +revert
  rw [slot,List.length_append,u,copies.length,show Y.length=5 from rfl,clock]
  dsimp only
  omega

theorem layerAppend (u v : Tape) (n : Nat) :
    layer (u++v) n=layer u n++layer v n := List.flatMap_append

theorem layerCons (d : Digit) (v : Tape) (n : Nat) :
    layer (d::v) n=slot d n++layer v n := rfl

theorem layerWidth (v : Tape) (n : Nat) : ∃m,(layer v n).length=5*m := by
  induction v with
  | nil => exact ⟨0,rfl⟩
  | cons d v ih =>
    obtain ⟨k,g⟩ := ih
    rw [layerCons,List.length_append,slotWidth,g,←Nat.mul_add]
    exact ⟨_,rfl⟩

theorem wide (v : Tape) (h : v≠[]) (n : Nat) : n<(layer v n).length := by
  cases v with
  | nil => contradiction
  | cons d v => rw [layerCons,List.length_append,slotWidth];omega

end Rule30.ForwardLoom.Bobbin.Trit
