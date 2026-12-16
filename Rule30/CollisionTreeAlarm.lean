import Rule30.CollisionTree
import Rule30.CollisionPolynomialSize

/-! The same sixteen fixed sites test bounded halting on all finite
tables and inputs. Varying the budget still requires a new row. -/
namespace Rule30.Collision.Tree
open Polynomial Cutoff
variable {Q : Type}

def leaves (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) := compile p k i x y []
def panel (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) := install (leaves p k i x y)
def budget (p : Q → Two.Instr Q) (k : Nat) (i : Q) := cost (leaves p k i [] [])
def byTick (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :=
  ∃j≤k,Two.stopped p (iterateSource (Two.step p) s j)

theorem shape (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y g u v w : Word)
    (l : g.length=w.length) :
    size (compile p k i x y g)=size (compile p k i u v w) := by
  induction k generalizing i x y g u v w with
  | zero => simp [compile,leaf,size,l]
  | succ k ih =>
    rw [compile,compile]
    cases p i with
    | halt => simp [leaf,size,l]
    | incX j | incY j => exact ih _ _ _ _ _ _ _ l
    | decX a b | decY a b =>
      rw [size_add,size_add]
      congr 1 <;> apply ih <;> simp [l]

theorem constant (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) :
    cost (leaves p k i x y)=budget p k i := by
  unfold budget cost leaves
  rw [shape p k i x y [] [] [] [] rfl]

theorem single (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) :
    value (leaves p k i x y)=↑(running p (state i x y) k).toNat := by
  rw [leaves,computed]
  cases running p (state i x y) k <;> rfl

theorem time (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) :
    Weighted.duration 1 (program (leaves p k i x y))=
      budget p k i+60*(running p (state i x y) k).toNat := by
  rw [(atTime _ _ (single p k i x y)).1,constant]

theorem through (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    byTick p s k ↔ Two.stopped p (iterateSource (Two.step p) s k) := by
  have plus (s : Two.Config Q) (a b : Nat) :
      iterateSource (Two.step p) s (a+b)=
        iterateSource (Two.step p) (iterateSource (Two.step p) s a) b := by
    induction a generalizing s with
    | zero => rw [Nat.zero_add];rfl
    | succ a ih => rw [Nat.succ_add];exact ih (Two.step p s)
  constructor
  · rintro ⟨j,h,t⟩
    rw [← Nat.add_sub_of_le h,plus,Two.fixed t]
    exact t
  exact fun h => ⟨k,Nat.le_refl _,h⟩

theorem halt (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    (running p s k).toNat=0 ↔ byTick p s k := by
  rw [through,running,Two.stopped]
  cases p (iterateSource (Two.step p) s k).pc <;> simp [live]

theorem exact (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) (t : Nat) :
    detector.fires (run (panel p k i x y) t) ↔
      t=due (budget p k i) ∧ byTick p (state i x y) k := by
  rw [panel,direct _ (by rw [single];omega),constant,single,←halt]
  omega

theorem stationary (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Word) :
    detector.eventually (panel p k i x y) ↔ byTick p (state i x y) k := by
  simp only [Detector.eventually,exact,exists_eq_left]

theorem heights (n : Nat) : height (List.replicate n true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,height,ih]

def row (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :=
  panel p k s.pc (List.replicate s.x true) (List.replicate s.y true)

theorem bounded (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    detector.eventually (row p s k) ↔ byTick p s k := by
  rw [row,stationary,state,heights,heights]

theorem monotone (p : Q → Two.Instr Q) (s : Two.Config Q) {k j : Nat} (l : k≤j)
    (h : detector.eventually (row p s k)) : detector.eventually (row p s j) := by
  obtain ⟨r,b,v⟩ := (bounded p s k).mp h
  exact (bounded p s j).mpr ⟨r,Nat.le_trans b l,v⟩

theorem someRow (p : Q → Two.Instr Q) (s : Two.Config Q) :
    (∃k,detector.eventually (row p s k)) ↔ Halts (Two.step p) (Two.stopped p) s := by
  simp only [bounded,through,Halts]

theorem eight {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    (∃k,detector.eventually (row p s k)) ↔
      Halts CTS.next CTS.halted
        (CTS.initial (DoubleRelay.Bobbin.Track.Binary.source p)
          (DoubleRelay.Bobbin.Track.Binary.input p s)) :=
  (someRow p s).trans (DoubleRelay.Bobbin.Track.Binary.correct p s).symm

end Rule30.Collision.Tree
