import Rule30.TwoSixTilePanel

/-!
One physical update of both registers, with a finite external
controller selecting a lane from two literal answers. Iteration
below includes a fresh installation between updates.
-/
namespace Rule30.Two.Six.Tile
variable {Q : Type}

def choose (x : Row) (q : Q) : Instr Q → Q × Mode
  | .incX a => (a,.twice)
  | .incY a => (a,.triple)
  | .decX a b => if run x 1 10 then (a,.half) else (b,.stay)
  | .decY a b => if run x 6 5 then (a,.third) else (b,.stay)
  | .halt => (q,.stay)

def collect (x : Row) (n : Nat) (m : Mode) :=
  List.ofFn fun i : Fin (n+1) => read (run x 7) (lane n m+site i.val) m

def observe (x : Row) (n : Nat) (q : Q) (instr : Instr Q) : Finite.Record Q :=
  let u := choose x q instr
  (u.1, collect x n u.2)

def cycle (p : Q → Instr Q) (z : Finite.Record Q) :=
  observe (panel z.2) z.2.length z.1 (p z.1)

theorem picked (xs : List Nat) (h : Allowed xs) (q : Q) (r : Instr Q) :
    choose (panel xs) q r=select q (data xs 0) r := by
  obtain ⟨a,b⟩ := probes xs h
  cases r <;> simp [choose,select,a,b]

theorem collected (xs : List Nat) (h : Allowed xs) (m : Mode) :
    collect (panel xs) xs.length m=sweep m 0 xs := by
  apply List.ext_getElem
  · simp [collect,length]
  intro i a b
  simp only [collect,List.getElem_ofFn]
  rw [all_modes xs h m i (by rw [length] at b;omega)]
  simp [data,b]

theorem exact (p : Q → Instr Q) (z : Finite.Record Q) (h : Allowed z.2) :
    cycle p z=Finite.step p z := by
  simp only [cycle,observe,picked z.2 h,collected z.2 h,Finite.step]

theorem rounds (p : Q → Instr Q) (z : Finite.Record Q) (h : Allowed z.2) (k : Nat) :
    iterateSource (cycle p) z k=iterateSource (Finite.step p) z k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [iterateSource,iterateSource,exact p z h,ih]
    exact safe _ h

theorem equivalent (p : Q → Instr Q) (c : Config Q) :
    Halts (Two.step p) (Two.stopped p) c ↔
    Halts (cycle p) (Finite.stopped p) (Finite.initial c) := by
  rw [Finite.equivalent]
  apply exists_congr
  intro k
  rw [rounds p _ (digits (initial c.x c.y))]

end Rule30.Two.Six.Tile
