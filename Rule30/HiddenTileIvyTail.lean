import Rule30.HiddenTileIvyDiscard

/-! Every later step after an edit reads the same cyclic table.
There is a fresh tape but no new installation or change of phase. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open Willow (Slot older newer)
open Twig (input state reset Strike)
open CTS (Program Config)

def rest (p : Program) (n : Nat) (w : Word) : Nat → Word
  | 0 => w
  | u+1 => takeOne (table p (n+u)) (rest p n w u)

variable {x : Row} {p : Program} {w : Word} {k d j n : Nat}

theorem cursor.next (p : Program) (k : Nat) :
    (↑(cursor p k)+1:Nat)%p.size=↑(cursor p (k+1)) :=
  Nat.mod_add_mod _ _ _

theorem rest.succ (p : Program) (n : Nat) (w : Word) (k : Nat) :
    rest p n w (k+1)=rest p (n+1) (takeOne (table p n) w) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rest,ih,rest,show n+(k+1)=n+1+k by omega]

theorem rest.empty (p : Program) (n k : Nat) : rest p n [] k=[] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rest,ih];rfl

theorem rest.source (p : Program) (n : Nat) (w : Word) (k : Nat) :
    rest p n w k=(iterateSource CTS.next (⟨cursor p n,w⟩ : Config p) k).tape := by
  induction k generalizing n w with
  | zero => rfl
  | succ k ih =>
    rw [iterateSource]
    cases w with
    | nil => rw [rest.empty,show CTS.next (⟨cursor p n,[]⟩ : Config p)=⟨cursor p n,[]⟩ by rfl,←ih,rest.empty]
    | cons b u =>
      have e : CTS.next (⟨cursor p n,b::u⟩ : Config p)=
          ⟨cursor p (n+1),takeOne (table p n) (b::u)⟩ := by
        simp only [CTS.next,takeOne,table]
        congr 1
        exact Fin.ext (cursor.next p n)
      rw [e,rest.succ,ih]

theorem rest.fitsAll (s : Guarded p) (g : fits w) (b : w.length≤1) (k : Nat) :
    fits (rest p n w k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact g
    | succ k =>
      rw [rest]
      apply (ih k (by omega)).next (s _).1
      intro h
      cases k with
      | zero => exact b
      | succ k =>
        have e := ((s _).2 h).2
        rw [show n+(k+1)-1=n+k by omega] at e
        rw [rest,e,takeOne.empty]
        exact (ih k (by omega)).short

theorem rest.state (s : Guarded p) (g : fits w) (b : w.length≤1) (n k : Nat) :
    state (feed p) n (input w) k=input (rest p n w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Twig.state,ih]
    change input (takeOne _ _) = _
    rw [rest.fitsAll s g b,rest]

end Rule30.HiddenTile.Ivy.Fifo
