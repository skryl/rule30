import Rule30.BobbinTritPort

/-! The unique active packet can be erased by changing a single one
to a zero. Its descendants then consist entirely of Y. All other
registers continue to grow. This section concerns edits to the
logical queue, distinct from edits to physical Rule 30 cells. -/
namespace Rule30.ForwardLoom.Bobbin.Trit
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps joined stable)
set_option Elab.async false

def stock (d s : Digit) := (d.val+s.val+1)/3+2
def leftOver (d : Digit) (n : Nat) := copies Y (n/3+stock d (clock n))
def cut (l : Tape) (n : Nat) (k : Digit) := (layer l n).length+localAt n k
def missing (l r : Tape) (d : Digit) (n m : Nat) :=
  layer l (n+1+m)++(leftOver d n++layer r (n+1+m))

theorem absent (d s k : Digit) (a : decide (d+s=k)=true) :
    Maps ((tail d s).set (test s k) false) (copies Y (stock d s)) := by
  unfold Maps
  decide +revert

theorem unused (d s k : Digit) :
    (copies Y (stock d s))[5*carry s+test (s+1) k]?=some false := by
  decide +revert

theorem shorter (d : Digit) (n : Nat) : (leftOver d n).length=5*((d.val+n+1)/3+2) := by
  unfold leftOver
  rw [copies.length,show Y.length=5 from rfl]
  unfold stock clock
  dsimp only
  omega

theorem low (d k : Digit) (n : Nat) :
    (leftOver d n)[localAt (n+1) k]?=some false := by
  rw [leftOver,blanks,localAt,clockNext,nextCount,Nat.mul_add, Nat.add_assoc,
    List.getElem?_append_right (by rw [copies.length,show Y.length=5 from rfl];omega),
    copies.length,show Y.length=5 from rfl,Nat.add_sub_cancel_left]
  exact unused _ _ _

variable {x : Word} {l r : Tape} {d k : Digit} {n j : Nat}

theorem erase (h : bit d n k=true) :
    Maps ((slot d n).set (localAt n k) false) (leftOver d n) := by
  rw [leftOver,blanks,slot,localAt,List.set_append_right _ _ (by
    rw [copies.length,show Y.length=5 from rfl];omega),copies.length,
    show Y.length=5 from rfl,Nat.add_sub_cancel_left]
  exact joined (stable _) (absent _ _ _ h)

theorem mark :
    (layer (l++d::r) n)[cut l n k]?=some (bit d n k) := by
  have e : localAt n k<(slot d n).length := (List.getElem?_eq_some_iff.mp (inside d n k)).choose
  rw [layerAppend,layerCons,cut,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left e,inside]

theorem lost (h : bit d n k=true) :
    Maps ((layer (l++d::r) n).set (cut l n k) false) (missing l r d n 0) := by
  have e : localAt n k<(slot d n).length := (List.getElem?_eq_some_iff.mp (inside d n k)).choose
  rw [layerAppend,layerCons,cut,List.set_append_right _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.set_append_left _ _ e]
  exact joined (transfer _ _) (joined (erase h) (transfer _ _))

theorem removed :
    (missing l r d n 0)[cut l (n+1) k]?=some false := by
  have e : localAt (n+1) k<(leftOver d n).length :=
    (List.getElem?_eq_some_iff.mp (low d k n)).choose
  rw [missing,Nat.add_zero,cut,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left e,low]

theorem erasedStep (m : Nat) :
    Maps (missing l r d n m) (missing l r d n (m+1)) :=
  joined (transfer _ _) (joined (stable _) (transfer _ _))

theorem gap (m : Nat) :
    (layer (l++d::r) (n+1+m)).length≥(missing l r d n m).length + 5*(m/3+1) := by
  rw [layerAppend,layerCons,missing]
  simp only [List.length_append,shorter,slotWidth]
  omega

theorem advance {u v : Word} (a : phase j=4) (z : line source x j=u) (h : Maps u v) :
    phase (j+u.length)=4 ∧ line source x (j+u.length)=v := by
  have g := Fifo.produced x j
  rw [Fifo.read,z,a] at g
  exact ⟨by rw [←scan.write,a];exact h.1,g.trans h.2⟩

def trail (l r : Tape) (d : Digit) (n j : Nat) : Nat → Nat
  | 0 => j+(layer (l++d::r) n).length
  | m+1 => trail l r d n j m+(missing l r d n m).length

theorem future (e : phase j=4) (h : bit d n k=true)
    (z : line source x j=(layer (l++d::r) n).set (cut l n k) false) (m : Nat) :
    phase (trail l r d n j m)=4 ∧ line source x (trail l r d n j m)=missing l r d n m := by
  induction m with
  | zero =>
    have f := advance e z (lost h)
    rw [List.length_set] at f
    exact f
  | succ m ih => exact advance ih.1 ih.2 (erasedStep _)

end Rule30.ForwardLoom.Bobbin.Trit
