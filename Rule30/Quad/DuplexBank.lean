import Rule30.Quad.DuplexArchive

/-! Simultaneous interventions at all collected records. The earliest
edits to one record cannot affect any other tested receiver in the
same return. The two masks on the first phase are independent of
the mask on the second. -/
namespace Rule30.Quad.Duplex
open Ruler

structure Edits where
  d : Nat → Bool
  c : Nat → Bool
  e : Nat → Bool

def patch (x : Row) (U V : Nat → Bool) (offset : Int) : Nat → Row
  | 0 => change x (slot 0+offset) (U 0) (V 0)
  | n+1 => change (patch x U V offset n) (slot (n+1)+offset) (U (n+1)) (V (n+1))

def layer (x : Row) (a : Edits) (n : Nat) := patch (frame x 2) a.d a.c 0 n

def marked (x : Row) (a : Edits) (n : Nat) :=
  patch (frame (layer x a n) 11) (fun _ => false) a.e (-18) n

def modified (q : Bool) (w : List Op) (a : Edits) (n : Nat) :=
  marked (frame (initial q w) (epoch n)) a n

variable {x y : Row} {k p : Int} {q : Bool} {w : List Op} {i m n : Nat}

private theorem distant (e : i<n) : slot n+72≤slot i := by
  have a := level_le (i:=i+1) e
  rw [level] at a
  have b : 2≤(2:Nat)^(36*level i+59) :=
    Nat.pow_le_pow_right (show (2:Nat)>0 by decide) (show 1≤36*level i+59 by omega)
  unfold slot cursor
  omega

private theorem untouched (x : Row) (U V : Nat → Bool) (a : p≤0) (n : Nat)
    (b : k>19) : patch x U V p n k=x k := by
  induction n with
  | zero =>
    have d := slot_le 0
    rw [patch,change,if_neg (by omega),if_neg (by omega),Bool.xor_false]
  | succ n ih =>
    have d := slot_le (n+1)
    rw [patch,change,if_neg (by omega),if_neg (by omega),Bool.xor_false,ih]

private theorem low (x : Row) (U V : Nat → Bool) (a : -18≤p)
    (b : k<slot n-20) : patch x U V p n k=x k := by
  induction n with
  | zero => rw [patch,change,if_neg (by omega),if_neg (by omega),Bool.xor_false]
  | succ n ih =>
    have d := distant (show n<n+1 by omega)
    rw [patch,change,if_neg (by omega),if_neg (by omega),Bool.xor_false,ih (by omega)]

theorem patch_last (x : Row) (U V : Nat → Bool) (a : -18≤p) (b : p≤0) (n : Nat) (lo : Int) :
    Changes x (patch x U V p n) (slot n+p) (U n) (V n) lo := by
  intro k _ h
  cases n with
  | zero => rfl
  | succ n =>
    have d := distant (show n<n+1 by omega)
    rw [patch,change,low _ _ _ a (by omega)]

theorem patch_at (x : Row) (U V : Nat → Bool) (a : -18≤p) (b : p≤0)
    (e : i≤n) (l : slot i-40≤k) (r : k≤slot i+30) :
    patch x U V p n k=change x (slot i+p) (U i) (V i) k := by
  induction e with
  | refl =>
    cases i with
    | zero => rfl
    | succ i =>
      have d := distant (show i<i+1 by omega)
      rw [patch,change,low _ _ _ a (by omega),change]
  | @step m e ih =>
    have d := distant (n:=m+1) (Nat.lt_succ_of_le e)
    rw [patch,change,if_neg (by omega),if_neg (by omega),Bool.xor_false,ih]

theorem marked_copy (a : Edits) (e : i≤n) (h : ∀ j≥slot i-40,y j=x j)
    (l : slot i-40≤k) (r : k≤slot i+8) :
    marked y a n k=finalWrite x (slot i) (a.d i) (a.c i) (a.e i) k := by
  have z : frame (layer y a n) 11 k=frame (early x (slot i) (a.d i) (a.c i)) 11 k := by
    apply light_cone
    intro j lo hi
    rw [layer,patch_at _ _ _ (by decide) (by decide) e (by omega) (by omega),early,
      change,change,Ruler.same h _ _ (by omega),Int.add_zero]
  rw [marked,patch_at _ _ _ (by decide) (by decide) e l (by omega),finalWrite,
    change,change,z]
  rfl

theorem modified_fixed (q : Bool) (w : List Op) (a : Edits) (n : Nat) :
    Wave.Fixed (modified q w a n) 19 1 := by
  have h : Wave.Fixed (layer (frame (initial q w) (epoch n)) a n) 19 1 :=
    ((fixed q w).shift _).shift 2 |>.keep (fun _ l => untouched _ _ _ (by decide) _ l)
  exact (h.shift 11).keep (fun _ l => untouched _ _ _ (by decide) _ l)

end Rule30.Quad.Duplex
