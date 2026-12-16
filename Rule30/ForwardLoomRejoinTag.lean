import Rule30.ForwardLoomRejoinHeart

/-! A single cyclic tag source supplies both sets of frames.
Between them the first prefix has produced exactly b copies of
0001 behind the entire unread train. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam

def raw (b : Bool) (w : Word) := lead b++w
def source (b : Bool) (w : Word) := start (raw b w)
def which (i : Nat) := 63+i
def command (b : Bool) (w : Word) (i : Nat) := whereAt (raw b w) (which i)

theorem prefixPhase (b : Bool) : Prefix (lead b) (!b) b.toNat := Recall.full _ _ _

theorem pending (b : Bool) (w : Word) :
    Path (source b w) (age (raw b w) (lead b) b.toNat) (entry (!b) w b.toNat) :=
  (prefixPhase b).path w

theorem offset (b : Bool) (w : Word) :
    first false (raw b w)=(verdict b w).map which := by
  rw [raw,(prefixPhase b).offset,length]
  rfl

theorem mark (b : Bool) (w : Word) :
    Halts CTS.next marked (source b w) ↔ ∃i,verdict b w=some i := by
  rw [source,Seam.source,offset]
  cases verdict b w <;> simp

variable {b : Bool} {w : Word} {i : Nat}

theorem hit (e : verdict b w=some i) :
    First (source b w) (command b w i) ∧
    firstGap (input b w) (sendAt i) ∧
    flag (run (input b w) (sendAt i))=issued (after (source b w) (command b w i)) := by
  have g := offset b w
  rw [e] at g
  change first false (raw b w)=some (which i) at g
  have s := (firstMark g).2
  exact ⟨s,(positive e).1,(positive e).2.trans
    (show issued (after (source b w) (command b w i))=[true,true] from s.1).symm⟩

theorem silent (e : verdict b w=none) :
    Safe (source b w) ∧ ¬doubleLow (input b w) := by
  have g := offset b w
  rw [e] at g
  exact ⟨noMark g,negative e⟩

theorem exact (b : Bool) (w : Word) :
    Halts CTS.next marked (source b w) ↔ doubleLow (code.row (b::w)) := by
  rw [installed,mark]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨_,(positive e).1.1⟩
  intro g
  cases h : verdict b w with
  | none => exact False.elim (negative h g)
  | some i => exact ⟨i,rfl⟩

end Rule30.ForwardLoom.Rejoin
