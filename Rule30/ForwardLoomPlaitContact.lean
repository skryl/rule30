import Rule30.ForwardLoomPlaitAlarm

/-! In each still-active pair the first write is transported
through all three right advances. On positive-depth inputs the
two ordinary phase values at the read heads are 0 or 3. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly (Phase data width)
open HiddenTile.Holly.Home.Nine
open Bobbin.Fifo (Digit)

def sample (x : Row) (k r : Nat) := run x (period6*(13*k+r))
def leftBit (x : Row) (k : Nat) := sample x k 6 7
def rightBit (x : Row) (k : Nat) := sample x k 9 4
def counter (x : Row) := 2*(x 4).toNat+(x 6).toNat
def value (b : Bool) : Digit := if b then 3 else 0
def reading (a b : Bool) (j : Fin 4) := if b then (arc a)[j.val]! else saved a

variable {x : Row} {i j k n r : Nat}

theorem Loaded.window (g : Loaded x i j n) (l : k<n) (h : r≤13) :
    Aligned (sample x k r) (control (plan i j n)) (6*(13*k+r))
      (eval (packet (decide (k=0)) (label i k) (label j k)) (start (intact i j k)) r) := by
  have a := Ready.after g (13*k+r)
  rwa [Plait.window _ _ l h,scan _ _ (by omega)] at a

theorem bit {x : Row} {f : Feed} {m : Nat} {a : Phase} (g : Aligned x f m a)
    (j : Nat) (l : j≤7) : x ↑j=(data a).testBit j := by
  have w : 8≤width a := (by decide : ∀p,8≤width p) _
  simpa using (g.word j (by omega)).symm

theorem Loaded.saved (g : Loaded x i j n) (l : k<n) (e : intact i j k=true) :
    Aligned (sample x k 6) (control (plan i j n)) (6*(13*k+6)) (Plait.saved (label i k)) := by
  have a := g.window l (show 6≤13 by decide)
  rwa [e,show start true=3 by rfl,(left _ _ _).2] at a

theorem Loaded.leftBit (g : Loaded x i j n) (l : k<n) (e : intact i j k=true) :
    Plait.leftBit x k=label i k :=
  (bit (g.saved l e) 7 (by decide)).trans (projections _ false).1

theorem lane (a b : Bool) (j : Fin 4) :
    let v := data (if b then (arc a)[j.val]! else saved a)
    v.testBit 7=a ∧
      2*(v.testBit 4).toNat+(v.testBit 6).toNat=(if b then j.val else 0) := by
  decide +revert +kernel

theorem Loaded.carry (g : Loaded x i j n) (l : k<n) (e : intact i j k=true) (u : Fin 4) :
    sample x k (6+u.val) 7=Plait.leftBit x k ∧
    counter (sample x k (6+u.val))=
      (if decide (k=0) || label j k then u.val else 0) := by
  have a := g.window l (show 6+u.val≤13 by omega)
  rw [e,show start true=3 by rfl,carried] at a
  rw [g.leftBit l e,counter,
    show sample x k (6+u.val) 7=_ from bit a 7 (by decide),
    show sample x k (6+u.val) 4=_ from bit a 4 (by decide),
    show sample x k (6+u.val) 6=_ from bit a 6 (by decide)]
  exact lane (label i k) (decide (k=0) || label j k) u

theorem header (i k : Nat) : (decide (k=0) || label (i+1) k)=label (i+1) k := by
  by_cases h : k=0
  · subst k
    obtain ⟨w,u⟩ := first i
    rw [label,labels,u]
    rfl
  rw [decide_eq_false h,Bool.false_or]

theorem Loaded.pivots (g : Loaded x (i+1) (j+1) n) (l : k<n)
    (e : intact (i+1) (j+1) k=true) :
    counter (sample x k 3)=(value (Plait.leftBit x k)).val ∧
    counter (sample x k 9)=(value (rightBit x k)).val ∧
    rightBit x k=label (j+1) k ∧ sample x k 9 7=Plait.leftBit x k := by
  have a := g.window l (show 3≤13 by decide)
  have b := g.window l (show 9≤13 by decide)
  rw [e,show start true=3 by rfl,(left _ _ _).1,header] at a
  rw [e,show start true=3 by rfl,atJudge,header] at b
  have v : rightBit x k=label (j+1) k :=
    (bit b 4 (by decide)).trans (projections _ _).2.2
  refine ⟨?_,?_,v,(g.carry l e 3).1⟩
  · rw [g.leftBit l e,counter,show sample x k 3 4=_ from bit a 4 (by decide),
        show sample x k 3 6=_ from bit a 6 (by decide)]
    cases label (i+1) k <;> decide
  rw [v,counter,show sample x k 9 4=_ from bit b 4 (by decide),
      show sample x k 9 6=_ from bit b 6 (by decide)]
  cases label (i+1) k <;> cases label (j+1) k <;> decide

end Rule30.ForwardLoom.Plait
