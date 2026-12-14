import Rule30.Quad.AmpArchive

/-! Diagnostics only. Two independent flip masks apply to all the
currently archived pairs simultaneously, after the ordinary writes. -/
namespace Rule30.Quad.Amp
open Ruler

def toggle (x : Row) (j : Int) (u v : Bool) : Row := fun k =>
  x k ^^ (if k=j-2 then u else if k=j-4 then v else false)

def patch (x : Row) (U V : Nat → Bool) : Nat → Row
  | 0 => toggle x (slot 0) (U 0) (V 0)
  | n+1 => toggle (patch x U V n) (slot (n+1)) (U (n+1)) (V (n+1))

def edited (q : Bool) (w : List Op) (U V : Nat → Bool) (n : Nat) :=
  patch (frame (initial q w) (epoch n+2)) U V n

variable {i n : Nat} {k : Int} {x : Row}

theorem distant (e : i<n) : slot n+28≤slot i := by
  have a := level_le (i:=i+1) e
  rw [level] at a
  have b : 2≤(2:Nat)^(14*level i+13) :=
    Nat.pow_le_pow_right (show (2:Nat)>0 by decide) (show 1≤14*level i+13 by omega)
  unfold slot cursor
  omega

theorem patch_low (x : Row) (U V : Nat → Bool) (a : k<slot n-4) :
    patch x U V n k=x k := by
  induction n with
  | zero => rw [patch,toggle,if_neg (by omega),if_neg (by omega),Bool.xor_false]
  | succ n ih =>
    have d := distant (show n<n+1 by omega)
    rw [patch,toggle,if_neg (by omega),if_neg (by omega),Bool.xor_false,ih (by omega)]

theorem patch_high (x : Row) (U V : Nat → Bool) (n : Nat) (a : 0<k) :
    patch x U V n k=x k := by
  induction n with
  | zero =>
    have d := slot_le 0
    rw [patch,toggle,if_neg (by omega),if_neg (by omega),Bool.xor_false]
  | succ n ih =>
    have d := slot_le (n+1)
    rw [patch,toggle,if_neg (by omega),if_neg (by omega),Bool.xor_false,ih]

theorem patch_last (x : Row) (U V : Nat → Bool) (n : Nat) (lo : Int) :
    Changes x (patch x U V n) (slot n) (U n) (V n) lo := by
  intro k _ h
  cases n with
  | zero => rfl
  | succ n =>
    have d := distant (show n<n+1 by omega)
    rw [patch,toggle,patch_low _ _ _ (by omega)]

theorem patch_record (x : Row) (U V : Nat → Bool) (e : i≤n) :
    Changes x (patch x U V n) (slot i) (U i) (V i) (slot i-18) := by
  induction e with
  | refl => exact patch_last _ _ _ _ _
  | @step n e ih =>
    have d := distant (n:=n+1) (Nat.lt_succ_of_le e)
    intro k a b
    rw [patch,toggle,if_neg (by omega),if_neg (by omega),Bool.xor_false,ih _ a b]

theorem edited_cap (q : Bool) (w : List Op) (U V : Nat → Bool) (n : Nat) :
    Cap (edited q w U V n) := by
  have g := (cap q w).shift (epoch n+2)
  exact ⟨(patch_high _ _ _ _ (by decide)).trans g.1,fun i a =>
    (patch_high _ _ _ _ (by omega)).trans (g.2 _ a)⟩

theorem no_patch (x : Row) (n : Nat) : patch x (fun _ => false) (fun _ => false) n=x := by
  induction n with
  | zero => funext i;simp [patch,toggle]
  | succ n ih => funext i;simp [patch,toggle,ih]

end Rule30.Quad.Amp
