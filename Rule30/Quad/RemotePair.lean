import Rule30.Quad.RemoteTrace

/-!
Two early outputs of the stationary controller appear on separate
rays well outside the input. At tick 544 they are the raw bits of
sites 510 and 238. The ordinary run and two kinds of comparisons
share the same controller.
-/
namespace Rule30.Quad.Remote.Pair
open Compact (history processor)
open Fresh (assign)

def input (p q : Bool) : Nat :=
  0xe3e098800041 ||| (p.toNat <<< 4) ||| (q.toNat <<< 36)

def start (p q : Bool) := Station.seed processor false (input p q)
def packed (p q : Bool) := Station.payload false (input p q)
def after (p q : Bool) := run (start p q) 544
def snapshot (p q : Bool) := history (packed p q) 2

theorem started (p q : Bool) : State (start p q) (packed p q) := seed _ _

theorem midpoint (p q : Bool) : State (after p q) (snapshot p q) := (started p q).future 2

theorem inputs (p q : Bool) : start p q 18=p ∧ start p q 50=q := by
  have h : ∀ p q, (packed p q).testBit 17=p ∧ (packed p q).testBit 49=q := by decide +kernel
  have s := (started p q).word
  exact ⟨(s 17).symm.trans (h p q).1,(s 49).symm.trans (h p q).2⟩

theorem off (p q : Bool) (i : Int) (hi : i>61) : start p q i=false := by
  have k : ∀ p q, packed p q<2^61 := by decide +kernel
  rw [show i=1+↑(i-1).toNat by omega,←(started p q).word]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (k p q)
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

theorem separate (p q r s : Bool) (i : Int) (h : i≠18) (z : i≠50) :
    start p q i=start r s i := by
  by_cases left : i≤0
  · simp [start,Station.seed,left]
  by_cases high : i>61
  · rw [off _ _ _ high,off _ _ _ high]
  have ok : ∀ p q r s, ∀ k : Fin 61, k.val≠17 → k.val≠49 →
      (packed p q).testBit k.val=(packed r s).testBit k.val := by decide +kernel
  rw [show i=1+↑(i-1).toNat by omega,←(started p q).word,←(started r s).word]
  exact ok p q r s ⟨(i-1).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)

def rewritten (p q : Bool) := send (send (start false false) p) q
def modified (p q : Bool) := next (next (packed false false) p) q

def loaded (p q : Bool) := assign (assign (after false false) 510 p) 238 q
def replaced (p q : Bool) := fill (fill (snapshot false false) 509 p) 237 q

theorem substituted (p q : Bool) : State (rewritten p q) (modified p q) :=
  ((started false false).send p).send q

theorem reloaded (p q : Bool) : State (loaded p q) (replaced p q) :=
  ((midpoint false false).replace 509 (by decide) p).replace 237 (by decide) q

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private theorem records (p q : Bool) :
    bit (packed p q) 0=p ∧ bit (packed p q) 1=q ∧
    (snapshot p q).testBit 509=p ∧ (snapshot p q).testBit 237=q ∧
    (modified p q).testBit 509=p ∧ (modified p q).testBit 237=q :=
  by decide +revert +kernel

theorem issued (p q : Bool) : run (start p q) 35 1=p ∧ run (start p q) 307 1=q :=
  ⟨((started p q).read 0).trans (records p q).1,((started p q).read 1).trans (records p q).2.1⟩

theorem stored (p q : Bool) : after p q 510=p ∧ after p q 238=q := by
  have w := (midpoint p q).word
  have u := (records p q).2.2
  exact ⟨(w 509).symm.trans u.1,(w 237).symm.trans u.2.1⟩

theorem changed (p q : Bool) : rewritten p q 510=p ∧ rewritten p q 238=q := by
  have w := (substituted p q).word
  have u := (records p q).2.2.2.2
  exact ⟨(w 509).symm.trans u.1,(w 237).symm.trans u.2⟩

theorem exact (p q : Bool) :
    loaded p q 510=p ∧ loaded p q 238=q ∧
    ∀ i, i≠510 → i≠238 → loaded p q i=after false false i := by
  refine ⟨?_,?_,?_⟩
  · simp [loaded,assign]
  · simp [loaded,assign]
  intro i hi ho
  simp [loaded,assign,hi,ho]

theorem unedited : loaded false false=after false false := by
  funext i
  by_cases high : i=510
  · rw [high,(exact _ _).1,(stored _ _).1]
  by_cases low : i=238
  · rw [low,(exact _ _).2.1,(stored _ _).2]
  exact (exact _ _).2.2 i high low

end Rule30.Quad.Remote.Pair
