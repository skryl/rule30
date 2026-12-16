import Rule30.HiddenTileHollyNineProgram
import Rule30.HiddenTileIvyTape

/-! A finite catalogue assigns at most eight nonempty queue words to
each cyclic cursor. Each entry is one complete tape. Phase four always
means empty. Meaning may vary with the program cursor, so the same
register can represent more than nine words across a whole period. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Atlas

open Ivy.Fifo (Word takeOne line cursor)

structure Book where
  word : Phase → Word
  vacant : word 4=[]

def Book.index (b : Book) (w : Word) : Phase :=
  if w=[] then 4 else ((List.finRange 9).find? fun i => b.word i == w).getD 4

def Book.fits (b : Book) (w : Word) := b.word (b.index w)=w
instance (b : Book) (w : Word) : Decidable (b.fits w) := by unfold Book.fits;infer_instance

abbrev Catalog (p : CTS.Program) := Fin p.size → Book

variable {p : CTS.Program} {b : Book} {w : Word} {s : Catalog p} {k : Nat}

theorem Book.empty (u : b.fits w) : b.index w=4 ↔ w=[] := by
  constructor
  · intro h
    rw [←u,h,b.vacant]
  rintro rfl
  rw [index,if_pos rfl]

def atStep (s : Catalog p) (k : Nat) := s (cursor p k)
def label (s : Catalog p) (w : Word) (k : Nat) := (atStep s k).index (line p w k)
def Fits (s : Catalog p) (w : Word) := ∀k,(atStep s k).fits (line p w k)
def Closed (s : Catalog p) := ∀j : Fin p.size,∀i : Phase,
  (s (cursor p (j.val+1))).fits (takeOne (p.rules j) ((s j).word i))

def tables (s : Catalog p) : Program.Tables := fun k i =>
  (atStep s (k+1)).index (takeOne (Ivy.Fifo.table p k) ((atStep s k).word i))

theorem periodic (s : Catalog p) (k : Nat) : tables s (k+p.size)=tables s k := by
  have e (j : Nat) : cursor p (j+p.size)=cursor p j := Fin.ext (Nat.add_mod_right _ _)
  funext i
  rw [tables,tables,atStep,atStep,atStep,atStep,Ivy.Fifo.table,Ivy.Fifo.table,
    show k+p.size+1=k+1+p.size by omega,e,e]

theorem closed (h : Closed s) (l : (atStep s 0).fits w) : Fits s w := by
  intro k
  induction k with
  | zero => exact l
  | succ k ih =>
    have a := h (cursor p k) (label s w k)
    have e : cursor p ((cursor p k).val+1)=cursor p (k+1) := by
      apply Fin.ext
      change (k%p.size+1)%p.size=(k+1)%p.size
      exact Nat.mod_add_mod _ _ _
    rw [e] at a
    change (atStep s (k+1)).fits (takeOne (Ivy.Fifo.table p k)
      ((atStep s k).word ((atStep s k).index (line p w k)))) at a
    rwa [ih,←Ivy.Fifo.tick] at a

theorem update (h : Fits s w) (k : Nat) :
    tables s k (label s w k)=label s w (k+1) := by
  rw [tables,label,label,h k,Ivy.Fifo.tick]

theorem stateAt (h : Fits s w) (k : Nat) :
    Program.value (tables s) (label s w 0) k=label s w k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Program.value,ih,update h]

def initial (s : Catalog p) (w : Word) := List.replicate (label s w 0).val false
def encode (s : Catalog p) (e : Encoding) : Encoding :=
  {e with data := fun w => e.data (initial s w),start := fun w => e.start (initial s w)}
def Loaded (x : Row) (s : Catalog p) (w : Word) :=
  Program.Loaded x (tables s) (label s w 0)
def emptyTime (p : CTS.Program) (w : Word) (t : Nat) :=
  ∃n,t=1228700*n+952 ∧ line p w n=[]

theorem common (s : Catalog p) : ∃e : Encoding,∀w,Loaded (e.row w) s w := by
  obtain ⟨e,h⟩ := Program.installAll p.positive (periodic s)
  exact ⟨encode s e,fun w => h (label s w 0)⟩

variable {x : Row}

theorem Loaded.read (g : Loaded x s w) (h : Fits s w) (k : Nat) :
    shows (run x (1228700*k)) (label s w k) ∧
    (atStep s k).word (label s w k)=line p w k :=
  ⟨(Program.Loaded.read g k _).mpr (stateAt h k).symm,h k⟩

theorem Loaded.detect (g : Loaded x s w) (h : Fits s w) (t : Nat) :
    (found x t ↔ emptyTime p w t) ∧ (detector.fires (run x t) ↔ emptyTime p w t) := by
  have a := Program.Loaded.alarm g t
  rw [a.1,a.2,and_self,Program.signal,emptyTime]
  have e (n : Nat) : Program.value (tables s) (label s w 0) n=4 ↔ line p w n=[] := by
    rw [stateAt h]
    exact Book.empty (h n)
  simp only [e]

theorem Loaded.heartbeat (g : Loaded x s w) (h : Fits s w) (n : Nat) :
    run x (1228700*n+1438) sensor=false ↔ line p w n=[] := by
  rw [Program.Loaded.heartbeat g,stateAt h,decide_eq_false_iff_not,Ne,Decidable.not_not]
  exact Book.empty (h n)

end Rule30.HiddenTile.Holly.Home.Nine.Atlas
