import Rule30.HiddenTileIvyDrain

/-! A unary queue can be represented by a phase-dependent
height and one of three register states. The physical map uses
only two adjacent appendants. Heights are proof witnesses. -/
namespace Rule30.HiddenTile.Ivy.Count
open CTS (Program)
open Willow (Slot older)
open Twig (Feed input)
open Fifo (Word table takeOne)

def cut (p : Program) (k : Nat) :=
  table p k==[] && table p (k+1)==[true,true]
def maps (p : Program) : Feed := fun k i =>
  if i=0 then 0 else if i=1 then (if table p k=[] then 3 else 2)
  else if i=2 then (if cut p k then 0 else 2) else 3

structure Profile (p : Program) (h : Nat → Nat) : Prop where
  first : h 0=1
  balance : ∀k,(table p k=[true,true] ∧ h (k+1)=h k+1) ∨
    (table p k=[] ∧ h k=h (k+1)+1)
  boundary : ∀k,cut p k=true ↔ h (k+1)=0

def allowed (v : Nat) (i : Slot) := i=0 ∨ i=3 ∨ (i=2 ∧ 0<v)
def count (v : Nat) (i : Slot) := if i=3 then v+2 else if i=2 then v else 0
def ones (n : Nat) : Word := List.replicate n true
def tape (v : Nat) (i : Slot) := ones (count v i)

variable {p : Program} {h : Nat → Nat} {k n : Nat} {i : Slot}

theorem repeats (p : Program) : Repeats (maps p) 0 p.size := by
  have r (k : Nat) : table p (k+p.size)=table p k := by
    have e : Fifo.cursor p (k+p.size)=Fifo.cursor p k := Fin.ext (Nat.add_mod_right _ _)
    rw [table,table,e]
  refine ⟨p.positive,fun k _ => ?_⟩
  funext i
  simp only [maps,cut,r,show k+p.size+1=k+1+p.size by omega]

theorem grow (l : 0<n) : takeOne [true,true] (ones n)=ones (n+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  change takeOne [true,true] (true::ones m)=ones (m+2)
  rw [takeOne,if_pos rfl]
  clear l
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (true :: ·) ih

theorem pop (n : Nat) : takeOne [] (ones (n+1))=ones n := by rw [takeOne.empty];rfl

theorem tape.full (n : Nat) : tape n 3=ones (n+2) := rfl
theorem tape.live (n : Nat) : tape n 2=ones n := rfl

theorem tape.empty (a : allowed n i) : tape n i=[] ↔ i=0 := by
  rcases a with rfl|rfl|⟨rfl,l⟩
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by rw [tape.full,ones,List.replicate_succ];simp) (by decide)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  exact iff_of_false (by rw [tape.live,ones,List.replicate_succ];simp) (by decide)

theorem tape.head (a : allowed n i) : (tape n i).head?.getD false=older i := by
  rcases a with rfl|rfl|⟨rfl,l⟩
  · rfl
  · rfl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rfl

theorem maps.full (p : Program) (k : Nat) : maps p k 3=3 := rfl
theorem maps.live (p : Program) (k : Nat) : maps p k 2=if cut p k then 0 else 2 := rfl
theorem maps.drop (p : Program) (k : Nat) : maps p k 1=if table p k=[] then 3 else 2 := rfl

end Rule30.HiddenTile.Ivy.Count
