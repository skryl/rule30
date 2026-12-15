import Rule30.WatchHeadFirstMark

/-!
The unmarked command appends 10. The marked command appends 00.
Input 1 therefore generates the very first mark. Input 10 writes
forever without marking. Both commands run on that negative branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
open Pulse (Word)
open CTS (Program)
open FirstMark (Input tape covers)

def prog : Program := ⟨2,by decide,fun i => [decide (i.val=0),false]⟩

def goal : Plan.Target where
  prog := prog
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;exact (show 2≤2 by decide)

def source (w : Word) (n : Nat) := iterateSource CTS.next (CTS.initial prog w) n
def marked (w : Word) := Halts CTS.next goal.marked (CTS.initial prog w)

def yes (k : Input) : Bool :=
  match k with
  | .i | .zi | .ii => true
  | _ => false

theorem later (w : Word) : ¬goal.marked (source w 0) := by
  intro h
  exact (by decide : (0:Nat)≠1) (congrArg Fin.val h.1)

theorem made :
    (source [true] 1).tape=[true,false] ∧ goal.marked (source [true] 1) :=
  ⟨rfl,rfl,rfl⟩

theorem cycle (n : Nat) :
    source [true,false] (2*n)=source [true,false] 0 ∧
    source [true,false] (2*n+1)=source [true,false] 1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ih

theorem productive (n : Nat) :
    (source [true,false] (2*n)).tape=[true,false] ∧
    (source [true,false] (2*n+1)).tape=[false,true,false] := by
  rw [(cycle n).1,(cycle n).2]
  exact ⟨rfl,rfl⟩

theorem unmarked (n : Nat) :
    ¬goal.marked (source [true,false] n) ∧ ¬CTS.halted (source [true,false] n) := by
  have e := cycle (n/2)
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with a|a
  · rw [a,e.1]
    exact ⟨later _,fun h => nomatch (show [true,false]=[] from h)⟩
  rw [a,e.2]
  exact ⟨fun h => (by decide : some false ≠ some true) h.2,
    fun h => nomatch (show [false,true,false]=[] from h)⟩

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

theorem second (k : Input) (h : yes k=true) : goal.marked (source (tape k) 1) := by
  cases k <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem classification (k : Input) : marked (tape k) ↔ yes k=true := by
  refine ⟨?_,fun h => ⟨1,second k h⟩⟩
  rintro ⟨n,h⟩
  cases k
  · exact False.elim (noOnes _ (by decide : true ∉ ([] : Word)) n h)
  · exact False.elim (noOnes _ (by decide : true ∉ [false]) n h)
  · rfl
  · exact False.elim (noOnes _ (by decide : true ∉ [false,false]) n h)
  · rfl
  · exact False.elim ((unmarked n).1 h)
  · rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
