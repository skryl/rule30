import Rule30.BobbinLogicReturnCyclerTwinWitness

/-! The pattern 100011 in the ordinary sequence of consumed
bits. An appendant ends with a zero. The final two adjacent highs
of this pattern can therefore only come from a label 4. With the
preceding four bits they require an immediately preceding 4.
The automaton also covers the initial literal slots. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 12000

def pattern : Word := [true,false,false,false,true,true]

abbrev Mode := Fin 7

/-- The matched prefix length. Six is absorbing. -/
def advance (q : Mode) (b : Bool) : Mode :=
  match q.val with
  | 0 => if b then 1 else 0
  | 1 => if b then 1 else 2
  | 2 => if b then 1 else 3
  | 3 => if b then 1 else 4
  | 4 => if b then 5 else 0
  | 5 => if b then 6 else 2
  | _ => 6

def run (q : Mode) (w : Word) := w.foldl advance q

theorem join (q : Mode) (x y : Word) : run q (x++y)=run (run q x) y :=
  List.foldl_append

theorem caught (q : Mode) : run q pattern=6 := by decide +revert +kernel

theorem forever (w : Word) : run 6 w=6 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem startup (w : Tape) : run 0 (Energy.literal 4 w)=0 := by
  have slots (q : Mode) (k : q.val≤4) : (run q (w.flatMap Gate.slot)).val≤4 := by
    induction w generalizing q with
    | nil => exact k
    | cons d w ih =>
      rw [List.flatMap_cons,join]
      exact ih _ ((show ∀q : Mode, q.val≤4 → ∀d : Digit,
        (run q (Gate.slot d)).val≤4 by decide +kernel) _ k _)
  rw [Energy.literal,join]
  exact (show ∀q : Mode, q.val≤4 → run q (List.replicate 4 false)=0
    by decide +kernel) _ (slots 0 (by decide))

def Bound (b : Bool) (q : Mode) :=
  if b then q=2 else q=0 ∨ q=3 ∨ q=4

instance (b : Bool) (q : Mode) : Decidable (Bound b q) := by unfold Bound;infer_instance

def check : Bool → Tape → Bool → Bool
  | i,[],j => i==j
  | i,d::w,j => (!(i && d==4)) && check (d==4) w j

def Clean (i : Bool) (w : Tape) (j : Bool) := check i w j=true

instance (i : Bool) (w : Tape) (j : Bool) : Decidable (Clean i w j) := by
  unfold Clean
  infer_instance

theorem single (b : Bool) (q : Mode) (d : Digit) (h : Bound b q)
    (e : (!(b && d==4))=true) :
    Bound (d==4) (run q (birth d)) := by decide +revert +kernel

variable {u v : Tape} {i j k : Bool}

theorem Clean.sound (a : Clean i u j) {q : Mode} (h : Bound i q) :
    Bound j (run q (children u)) := by
  induction u generalizing i q with
  | nil =>
    have e : i=j := beq_iff_eq.mp a
    exact e ▸ h
  | cons d u ih =>
    rw [Clean,check,Bool.and_eq_true] at a
    rw [children,List.flatMap_cons,join]
    exact ih a.2 (single _ _ _ h a.1)

theorem Clean.join (a : Clean i u j) (b : Clean j v k) : Clean i (u++v) k := by
  induction u generalizing i with
  | nil =>
    have e : i=j := beq_iff_eq.mp a
    exact e.symm ▸ b
  | cons d u ih =>
    rw [Clean,check,Bool.and_eq_true] at a
    rw [Clean,List.cons_append,check,Bool.and_eq_true]
    exact ⟨a.1,ih a.2⟩

theorem Clean.many (a : Clean i u i) (n : Nat) : Clean i (rep u n) i := by
  induction n with
  | zero => exact beq_iff_eq.mpr rfl
  | succ n ih => exact a.join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch
