import Rule30.Quad.Rising

/-!
One finite register transfer at site 8 lifts to a transfer between
arbitrarily distant sites on the same physical row. A change at the
first site reaches the second and reverses its later detector.
-/
namespace Rule30.Quad.Rising
open Remote.Store (Same)
open Parity.Choice.Link (Chain)
open Compact (alarm)
open Fresh (assign)

def target (m q : Nat) := delay m+delay m*q
def first (x : Row) (m : Nat) := run x (delay m)
def setFirst (x : Row) (m : Nat) (p : Bool) := assign (first x m) (↑(delay m)+8) p
def second (x : Row) (m q k : Nat) (p : Bool) :=
  run (setFirst x m p) (delay m*q+k)
def setSecond (x : Row) (m q k : Nat) (p v : Bool) :=
  assign (second x m q k p) (↑(target m q)+8) v

variable {x y : Row} {m q k d r : Nat} {b : Bool}

theorem before (h : Bounded x r) (deep : r+512<m) :
    first x m (↑(delay m)+8)=x 8 :=
  shifted (j:=8) h (m:=m) (by omega) 8 (by decide)

theorem ordinary (h : Bounded x r) (deep : r+512<m) :
    setFirst x m (x 8)=first x m := by
  funext j
  rw [setFirst,assign]
  split
  · subst j;exact (before h deep).symm
  rfl

theorem align (h : Bounded x r) (bound : 8≤r) (deep : r+512<m)
    (q k : Nat) (p : Bool) :
    Same (shift (second x m q k p) (target m q))
      (run (assign x 8 p) k) (-512+↑k) := by
  have w := shifted (j:=(-512)) h (m:=m) (by omega)
  have s := replace w 8 p
  have u : Bounded (setFirst x m p) (r+delay m) :=
    (h.after _).replace _ (by omega) _
  have e := travel (r:=r) (m:=m) s u (by omega) q
  have z := onward e k
  rw [←run_add] at z
  exact z

theorem gate (h : Same x y (-25)) : alarm.fires x ↔ alarm.fires y := by
  rw [Compact.fires,Compact.fires,h 1 (by decide)]
  suffices Compact.Phase x ↔ Compact.Phase y from and_congr_left' this
  constructor
  · intro u i hi
    rw [←h _ (by omega)]
    exact u i hi
  intro u i hi
  rw [h _ (by omega)]
  exact u i hi

theorem arrive (w : Chain x k d b) (h : Bounded x r) (bound : 8≤r)
    (deep : r+512<m) (short : k+d≤13) (q : Nat) (p : Bool) :
    let y := second x m q k p
    let z := shift (run y d) (target m q)
    y (↑(target m q)+8)=(x 8 ^^ p) ∧
    z 1=(b ^^ (x 8 ^^ p)) ∧
    (alarm.fires z ↔ (b ^^ (x 8 ^^ p))=true) := by
  have s := align h bound deep q k p
  have z := onward s d
  have e := w.input p
  have g : Same (shift (run (second x m q k p) d) (target m q))
      (run (run (assign x 8 p) k) d) (-25) := by
    intro i hi;exact z i (by omega)
  refine ⟨(s 8 (by omega)).trans e.data,(g 1 (by decide)).trans e.result,?_⟩
  rw [gate g,Compact.fires,and_iff_right e.read.marker,e.result]

theorem restore (w : Chain x k d b) (h : Bounded x r) (bound : 8≤r)
    (deep : r+512<m) (short : k+d≤13) (q : Nat) (p v : Bool) :
    let z := shift (run (setSecond x m q k p v) d) (target m q)
    z 1=(b ^^ v) ∧ (alarm.fires z ↔ (b ^^ v)=true) := by
  have s := replace (align h bound deep q k p) 8 v
  have z := onward s d
  have g : Same (shift (run (setSecond x m q k p v) d) (target m q))
      (run (assign (run (assign x 8 p) k) 8 v) d) (-25) := by
    intro i hi;exact z i (by omega)
  have e := w.mediate p v
  exact ⟨(g 1 (by decide)).trans e.2.2.1,(gate g).trans e.2.2.2.1⟩

end Rule30.Quad.Rising
