import Rule30.WatchHeadSentryReturn
import Rule30.CompassQueueFastRun

/-!
The first command is unmarked. On tape 1 it appends a one, which
becomes the first marked symbol. On tape 10 a first miss and a second
unmarked write intervene. The marker test is always the same.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
open Pulse (Word)
open CTS (Program)

def prog : Program := ⟨2,by decide,fun i => [decide (i.val=0)]⟩

def goal : Plan.Target where
  prog := prog
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;exact (show 1≤2 by decide)

def source (w : Word) (n : Nat) := iterateSource CTS.next (CTS.initial prog w) n
def marked (w : Word) := Halts CTS.next goal.marked (CTS.initial prog w)

theorem later (w : Word) : ¬goal.marked (source w 0) := by
  intro h
  exact (by decide : (0:Nat)≠1) (congrArg Fin.val h.1)

theorem made :
    (source [true] 1).tape=[true] ∧ goal.marked (source [true] 1) :=
  ⟨rfl,rfl,rfl⟩

theorem twice :
    (source [true,false] 1).tape=[false,true] ∧
    (source [true,false] 2).tape=[true] ∧
    ¬goal.marked (source [true,false] 1) ∧
    ¬goal.marked (source [true,false] 2) ∧
    goal.marked (source [true,false] 3) := by
  refine ⟨rfl,rfl,fun h => ?_,fun h => ?_,rfl,rfl⟩
  · exact (by decide : some false ≠ some true) h.2
  exact (by decide : (0:Nat)≠1) (congrArg Fin.val h.1)


inductive Input where
  | blank | z | i | zz | zi | iz | ii

def tape : Input → Word
  | .blank => []
  | .z => [false]
  | .i => [true]
  | .zz => [false,false]
  | .zi => [false,true]
  | .iz => [true,false]
  | .ii => [true,true]

theorem covers (w : Word) (h : w.length≤2) : ∃ k, w=tape k := by
  match w with
  | [] => exact ⟨.blank,rfl⟩
  | [false] => exact ⟨.z,rfl⟩
  | [true] => exact ⟨.i,rfl⟩
  | [false,false] => exact ⟨.zz,rfl⟩
  | [false,true] => exact ⟨.zi,rfl⟩
  | [true,false] => exact ⟨.iz,rfl⟩
  | [true,true] => exact ⟨.ii,rfl⟩
  | _::_::_::_ => simp at h

private theorem noOnes (c : CTS.Config prog) (z : true ∉ c.tape) (n : Nat) :
    ¬goal.marked (iterateSource CTS.next c n) := by
  induction n generalizing c with
  | zero =>
    intro h
    apply z
    exact List.mem_of_mem_head? h.2
  | succ n ih =>
    apply ih
    rw [CTS.next]
    split
    · exact z
    rename_i b u e
    simp [e] at z
    cases b <;> simp_all

def yes (k : Input) := (tape k).contains true

theorem classification (k : Input) : marked (tape k) ↔ yes k=true := by
  constructor
  · rintro ⟨n,h⟩
    apply Classical.byContradiction
    intro g
    exact noOnes (CTS.initial prog (tape k)) (by simpa [CTS.initial,yes] using g) n h
  intro g
  cases k
  · contradiction
  · contradiction
  · exact ⟨1,made.2⟩
  · contradiction
  · exact ⟨1,rfl,rfl⟩
  · exact ⟨3,twice.2.2.2.2⟩
  · exact ⟨1,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
