import Rule30.DoubleTapeThreePairPhysical

/-! Two ordinary instructions per round. The current label chooses
which register goes first. The second test keeps the first reply,
so all four pairs of replies may dispatch to independent labels. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

namespace Machine
open Schedule (loc walk lead limit)

structure Line where
  incX : Bool
  incY : Bool
  yFirst : State → Bool
  dispatch : Dispatch

abbrev Plan (d : Nat) := Fin (d+1) → Line

inductive Label (d : Nat) where
  | ready : Fin (d+1) → State → Label d
  | second : Fin (d+1) → State → Bool → Label d
  deriving DecidableEq, Repr

variable {d i a b : Nat} {p : Plan d} {q : State}

def update (up : Bool) (v : Nat) : Nat := if up then v+1 else v-1
def seen (up : Bool) (v : Nat) := up || decide (0<v)

def actX (up : Bool) (k : Bool → Label d) : Instr (Label d) :=
  if up then .incX (k true) else .decX (k true) (k false)
def actY (up : Bool) (k : Bool → Label d) : Instr (Label d) :=
  if up then .incY (k true) else .decY (k true) (k false)

def route (p : Plan d) (j : Fin (d+1)) (q : State) (x y : Bool) : Label d :=
  .ready (loc d (j.val+1)) (((p j).dispatch x).value y q)

def table (p : Plan d) : Label d → Instr (Label d)
  | .ready j q =>
    if q=2 then .halt else
    if (p j).yFirst q then actY (p j).incY (.second j q)
    else actX (p j).incX (.second j q)
  | .second j q r =>
    if (p j).yFirst q then actX (p j).incX (fun x => route p j q x r)
    else actY (p j).incY (route p j q r)

def line (p : Plan d) (i : Nat) := p (loc d i)
def X (p : Plan d) := walk (fun i => update (line p i).incX)
def Y (p : Plan d) := walk (fun i => update (line p i).incY)
def G (p : Plan d) : Gates := fun i => (line p i).dispatch
def A (p : Plan d) (a : Nat) : Flags := fun i => seen (line p i).incX (X p a i)
def B (p : Plan d) (b : Nat) : Flags := fun i => seen (line p i).incY (Y p b i)
def program (p : Plan d) (a b : Nat) := tables (G p) (A p a) (B p b)
abbrev visit (p : Plan d) (a b : Nat) (q : State) := eval (program p a b) q

theorem turn (h : visit p a b q i≠2) :
    visit p a b q (i+1)=((G p i) (A p a i)).value (B p b i) (visit p a b q i) :=
  PairTest.correct _ _ _ _ h

theorem line.rep (p : Plan d) (i : Nat) : line p (i+(d+1))=line p i := by
  rw [line,Schedule.loc.rep];rfl

theorem signals (p : Plan d) (a b i : Nat) (l : lead d a b≤i) :
    A p a (i+(d+1))=A p a i ∧ B p b (i+(d+1))=B p b i := by
  have v : Schedule.Ordered (X p a) (d+1) := by
    apply walk.ordered
    · intro j;rw [line.rep]
    intro j m n e
    unfold update
    split <;> omega
  have w : Schedule.Ordered (Y p b) (d+1) := by
    apply walk.ordered
    · intro j;rw [line.rep]
    intro j m n e
    unfold update
    split <;> omega
  have r := v.bounded (max a b) (s:=0) (Nat.le_max_left a b) (i:=i) (by rw [Nat.zero_add];exact l)
  have s := w.bounded (max a b) (s:=0) (Nat.le_max_right a b) (i:=i) (by rw [Nat.zero_add];exact l)
  rw [A,A,B,B,line.rep]
  simp only [seen,Nat.pos_iff_ne_zero,ne_eq,r,s,and_self]

theorem stable (p : Plan d) (a b i : Nat) (l : lead d a b≤i) :
    program p a b (i+(d+1))=program p a b i := by
  obtain ⟨r,s⟩ := signals p a b i l
  simp only [program,tables,r,s,G,line.rep]

theorem bound (e : ∀ j<i, visit p a b q j≠2) (h : visit p a b q i=2) :
    i≤limit d a b := Schedule.bound_of (stable p a b) e h

end Machine

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
