import Rule30.Quad.CarrySignal
import Rule30.Quad.RisingSchedule

/-!
At each increasing address the actual detector result becomes
two physical inputs for the next detector. Replacing this result
sets both inputs. Changing just one of the inputs in the ordinary
history can reverse the next detector. The two tests are separate.
-/
namespace Rule30.Quad.Carry.Rise
open Compact (AtRead alarm)
open Fresh (assign)
open Remote.Store (Same)
open Rising (Bounded shift delay travel onward shifted target)
open Parity.Choice (toggle Pair)

def start (x : Row) (m : Nat) (v : Bool) :=
  assign (run x (delay m)) (↑(delay m)+1) v

def transferred (x : Row) (m q t : Nat) (v : Bool) :=
  run (start x m v) (delay m*q+t)

variable {x y : Row} {r m q t : Nat} {b : Bool} {j : Int}

theorem ordinary (h : Bounded x r) (deep : r+512<m) :
    start x m (x 1)=run x (delay m) := by
  have e : run x (delay m) (↑(delay m)+1)=x 1 :=
    shifted (j:=1) h (m:=m) (by omega) 1 (by decide)
  rw [start,←e,unchanged]

theorem deliver (h : Bounded x r) (bound : 1≤r) (deep : r+512<m)
    (q t : Nat) (v : Bool) :
    Same (shift (transferred x m q t v) (target m q))
      (run (assign x 1 v) t) (-512+↑t) := by
  have w := shifted (j:=(-512)) h (m:=m) (by omega)
  have s := Rising.replace w 1 v
  have u : Bounded (start x m v) (r+delay m) :=
    (h.after _).replace _ (by omega) _
  have e := travel (r:=r) (m:=m) s u (by omega) q
  have z := onward e t
  rw [←run_add] at z
  exact z

theorem received (g : AtRead x) (h : Bounded x r) (bound : 1≤r) (deep : r+512<m)
    (q : Nat) (v : Bool) :
    transferred x m q 240 v (↑(target m q)+3)=(!v) ∧
    transferred x m q 241 v (↑(target m q)+1)=v :=
  ⟨(deliver h bound deep q 240 v 3 (by decide)).trans (set g v).1,
   (deliver h bound deep q 241 v 1 (by decide)).trans (set g v).2⟩

theorem untouched (h : Bounded x r) (deep : r+512<m) (q t : Nat) :
    transferred x m q t (x 1)=run x (target m q+t) := by
  rw [transferred,ordinary h deep,←run_add,target,Nat.add_assoc]

theorem basis (h : Bounded x r) (bound : 1≤r) (deep : r+512<m) (q t : Nat) :
    Same (shift (run x (target m q+t)) (target m q)) (run x t) (-512+↑t) := by
  have e := deliver h bound deep q t (x 1)
  rw [untouched h deep,unchanged] at e
  exact e

def intervene (x : Row) (E t : Nat) (j : Int) :=
  run (toggle (run x (E+t)) (↑E+j)) (272-t)

theorem analogous (h : Bounded x r) (bound : 1≤r) (deep : r+512<m)
    (q : Nat) (t : Nat) (le : t≤272) (hj : 1≤j) :
    Same (shift (intervene x (target m q) t j) (target m q)) (after x t j) (-25) := by
  have e := basis h bound deep q t
  have z := Rising.replace e j (!(run x t j))
  have w : run x (target m q+t) (↑(target m q)+j)=run x t j :=
    e j (by omega)
  have p := onward z (272-t)
  rw [intervene,toggle,w,after,toggle]
  intro i hi
  exact p i (by omega)

theorem active (h : Bounded x r) (bound : 1≤r) (deep : r+512<m)
    (q : Nat) (u : Used x t j b) (le : t≤272) (hj : 1≤j) :
    let E := target m q
    let y := run x (E+272)
    let z := intervene x E t j
    y (↑E+1)=run x 272 1 ∧
    z (↑E+1)=(!(y (↑E+1))) ∧
    (alarm.fires (shift z E) ↔ ¬alarm.fires (shift y E)) := by
  have a := analogous h bound deep q t le hj
  have c : Same (shift (run x (target m q+272)) (target m q)) (run x 272) (-25) :=
    fun i hi => basis h bound deep q 272 i (by omega)
  have w : run x (target m q+272) (↑(target m q)+1)=run x 272 1 :=
    c 1 (by decide)
  refine ⟨w,?_,?_⟩
  · dsimp only
    rw [w]
    exact (a 1 (by decide)).trans u.2.2.2.2
  rw [Rising.gate a,Rising.gate c]
  exact u.2.2.detector

end Rule30.Quad.Carry.Rise
