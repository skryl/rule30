import Rule30.HiddenTileIvyEmpty

/-! One physical slot represents one of four whole tapes.
An instruction map only consults its own appendant. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open Willow (Slot older newer)
open Twig (input state Feed)
open CTS (Program Config next)

abbrev Word := List Bool
def tape (i : Slot) : Word :=
  if newer i then [older i,true] else if older i then [true] else []
def fits (w : Word) := tape (input w)=w
def takeOne (a : Word) : Word → Word
  | [] => []
  | b::w => if b then w++a else w
def cursor (p : Program) (k : Nat) : Fin p.size := ⟨k%p.size,Nat.mod_lt _ p.positive⟩
def table (p : Program) (k : Nat) := p.rules (cursor p k)
def feed (p : Program) : Feed := fun k i => input (takeOne (table p k) (tape i))
def config (p : Program) (w : Word) (k : Nat) := iterateSource next (CTS.initial p w) k
def line (p : Program) (w : Word) (k : Nat) := (config p w k).tape
def Fits (p : Program) (w : Word) := ∀k,fits (line p w k)

variable {p : Program} {w : Word} {k : Nat}

theorem tape.round (i : Slot) : input (tape i)=i := by decide +revert

theorem tape.head (i : Slot) : (tape i).head?.getD false=older i := by decide +revert

theorem classify (w : Word) :
    fits w ↔ w=[] ∨ w=[false,true] ∨ w=[true] ∨ w=[true,true] := by
  constructor
  · intro g
    rw [←g]
    generalize input w=i
    decide +revert
  rintro (rfl|rfl|rfl|rfl) <;> rfl

theorem fits.empty (g : fits w) : input w=0 ↔ w=[] := by
  constructor
  · intro h
    rw [←g,h]
    rfl
  rintro rfl
  rfl

theorem fits.head (g : fits w) : older (input w)=w.head?.getD false := by
  rw [←tape.head,g]

theorem cyclic (p : Program) : Repeats (feed p) 0 p.size := by
  refine ⟨p.positive, fun k _ => ?_⟩
  have e : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  funext i
  rw [feed,feed,table,table,e]

theorem config.succ (p : Program) (w : Word) (k : Nat) :
    config p w (k+1)=next (config p w k) := by
  have a (c : Config p) (n : Nat) :
      iterateSource next c (n+1)=next (iterateSource next c n) := by
    induction n generalizing c with
    | zero => rfl
    | succ n ih => exact ih (next c)
  exact a _ _

theorem phase (g : line p w k≠[]) : (config p w k).phase=cursor p k := by
  unfold line at g
  induction k with
  | zero => exact Fin.ext (Nat.zero_mod _).symm
  | succ k ih =>
    rw [config.succ,next] at g ⊢
    cases a : (config p w k).tape with
    | nil => simp [a] at g
    | cons b u =>
      have e := ih (by rw [a];simp)
      simp only [e]
      apply Fin.ext
      exact (Nat.mod_add_mod _ _ _)

theorem tick (p : Program) (w : Word) (k : Nat) :
    line p w (k+1)=takeOne (table p k) (line p w k) := by
  rw [line,config.succ,next,line]
  cases a : (config p w k).tape with
  | nil => exact a
  | cons b u =>
    have e : (config p w k).phase=cursor p k := phase (by rw [line,a];simp)
    simp only [takeOne,table,e]

theorem stateAt (g : Fits p w) (k : Nat) :
    state (feed p) 0 (input w) k=input (line p w k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,Nat.zero_add,ih,feed,g k,tick]

end Rule30.HiddenTile.Ivy.Fifo
