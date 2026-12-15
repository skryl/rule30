import Rule30.HiddenTileIvyGapDates

/-! The entire sequence of pending tapes, raw misses and the
returning positive aperture in one live cycle. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Fifo (line)
open Literal (Mounted)
open Twig (Raw)

variable {x : Row} {n m u : Nat} {c : Bool}

theorem atPhase (a : c=true ∨ m=0) (l : u<span n) :
    slot n c true (span n*m+u)=
      if u=0 then 3 else if u=last n then 2 else 1 := by
  have e : slot n c true (span n*m+u)=current n (span n*m+u) := by
    rcases a with rfl|rfl
    · rw [returning]
    rw [Nat.mul_zero,Nat.zero_add]
    cases c
    · rw [finished,if_pos l]
    rw [returning]
  rw [e,current,place _ _ _ l]

theorem waits (a : c=true ∨ m=0) (l : u<zeros n) :
    line (program n c) [true] (span n*m+(u+1))=payload (zeros n-u) := by
  have z : u+1<span n := by unfold span last;omega
  have e := (source n c true (span n*m+(u+1))).2.symm
  change _=tape n _ (slot n c true _) at e
  rw [e,atPhase a z,if_neg (by omega),if_neg (by unfold last;omega),
    tape,if_neg (by decide),if_pos rfl,place _ _ _ z,if_neg (by omega),
    show last n-(u+1)=zeros n-u by unfold last;omega]

theorem Loaded.start (g : Loaded x n c true) (a : c=true ∨ m=0) :
    occupied x (span n*m) ∧ read x n (span n*m+1)=payload (zeros n) := by
  constructor
  · rw [Mounted.read g]
    change Willow.older (slot n c true (span n*m))=true
    have e := atPhase a (u:=0) (show 0<span n by unfold span;omega)
    rw [Nat.add_zero,if_pos rfl] at e
    rw [e]
    rfl
  rw [g.all]
  exact waits (u:=0) a (by unfold zeros;omega)

theorem Loaded.blanks (g : Loaded x n c true) (a : c=true ∨ m=0) (l : u<zeros n) :
    let k := span n*m+(u+1)
    read x n k=payload (zeros n-u) ∧ Raw (aperture x k) false ∧ ¬occupied x k := by
  dsimp only
  have e := waits a l
  have b := g.command (span n*m+(u+1))
  rw [e,show zeros n-u=(zeros n-u-1)+1 by omega] at b
  change Raw _ false at b
  exact ⟨(g.all _).trans e,b,fun p => by have := b.2.2.2.2.mp p;contradiction⟩

theorem Loaded.returning (g : Loaded x n c true) (a : c=true ∨ m=0) :
    let k := span n*m+last n
    read x n k=[true] ∧ Raw (aperture x k) true ∧
      occupied x k ∧ marked n c true k ∧
      riseAt (run x) 0 (anchor (span n*m+zeros n)+18) := by
  dsimp only
  have z : last n<span n := by unfold span;omega
  have e := atPhase a z
  rw [if_neg (by unfold last;omega),if_pos rfl] at e
  have b := Mounted.raw g (span n*m+last n)
  have s := (source n c true (span n*m+last n)).2.symm
  unfold slot at e
  rw [e] at b s
  refine ⟨(g.all _).trans s,b,b.2.2.2.2.mpr rfl,(marked.exact _ _ _ _).mpr e,?_⟩
  rw [g.dates]
  refine ⟨_,rfl,rfl,place _ _ _ (by unfold span last;omega),?_⟩
  rcases a with a|rfl
  · exact Or.inl a
  simp

end Rule30.HiddenTile.Ivy.Gap
