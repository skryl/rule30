import Rule30.Fanout

/-! The right copy can be recovered at *any* tick by a right-to-left
scan per elapsed step, without simulating to a common period. -/
namespace Rule30.Fanout
open Cascade Counter

/-- Read n cells, in physical order, going up to the front. -/
def window (f : Row) : Nat → List Bool
  | 0 => []
  | n+1 => f n :: window f n

theorem window_get (f : Row) (h : ∀ j < 0, f j = false) (n i : Nat) :
    (window f n)[i]?.getD false = f (n-1-i : Int) := by
  induction n generalizing i with
  | zero => rw [h _ (by omega)]; rfl
  | succ n ih =>
    rw [window]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem?_cons_succ, ih]
      congr 1
      omega

/-- Scan from the right. The two previously reconstructed bits suffice. -/
def restore (b : Bool) (xs : List Bool) :=
  (b ^^ (xs[0]?.getD false || xs[1]?.getD false)) :: xs

def undo (v : List Bool) := v.foldr restore []

theorem undo_step (x : Row) (r : Int) (hr : ∀ i, r < i → x i = false) (t n : Nat) :
    undo (window (frame x r (t+1)) n) = window (frame x r t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [window, undo, List.foldr_cons, ← undo, ih, restore, window_get _ (ahead x r hr t),
      window_get _ (ahead x r hr t), update, window, Int.ofNat_zero, Int.ofNat_one, Int.sub_zero,
      show (n-1-1:Int) = n-2 by omega]
    simp

def rewind (v : List Bool) : Nat → List Bool
  | 0 => v
  | t+1 => rewind (undo v) t

theorem rewind_eq (x : Row) (r : Int) (hr : ∀ i, r < i → x i = false) (n t : Nat) :
    rewind (window (frame x r t) n) t = window (frame x r 0) n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rewind, undo_step _ _ hr, ih]

def observeRight (w : List Bool) (t : Nat) :=
  window (frame (seed w) (width w.length-1) t) (width w.length)

def decodeRight (n t : Nat) (v : List Bool) :=
  let data := rewind v t
  List.ofFn fun i : Fin n => data[tap i.val]?.getD false

theorem recoverRight (w : List Bool) (t : Nat) :
    decodeRight w.length t (observeRight w t) = w := by
  simp only [decodeRight, observeRight, rewind_eq _ _ (blank w)]
  apply List.ext_getElem
  · simp
  intro i _ hi
  rw [List.getElem_ofFn, window_get _ (ahead _ _ (blank w) 0)]
  simp only [frame, run]
  rw [show (width w.length : Int)-1+↑(0:Nat)-(width w.length-1-tap i) = tap i by omega]
  exact stored w i hi

end Rule30.Fanout
