import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLatch
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareStorage

/-! The same encounter controls a second output. Five ticks after the
answer appears at site four, site ten either clears, copies or negates
the independent data bit. No part of the reader writes into the row. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare

private theorem past (x : Row) (i : Int) (d : Bool) (v : Word)
    (g : channel x i (register true d++v)) : channel x (i+11) v := by
  intro j
  rw [show i+11+↑j=i+↑(j+11:Nat) by omega,g]
  rfl

private theorem collided (x : Row) (s : Bool) (v : Word)
    (g : channel x 8 ((s ^^ true)::false::v)) : channel x 10 v := by
  intro j
  rw [show (10:Int)+↑j=8+↑(j+2:Nat) by omega,g]
  rfl

private theorem following (a b : Nat) (s d : Bool) (v : Word) (n : Nat)
    (h : n=visit a b+1) :
    channel (Rule30.run (input a b s d v) (8*n)) (east b-4*↑n+11)
      (store true d v n) := by
  by_cases l : a=b
  · subst b
    have g := together a s d v
    rw [←h] at g
    rw [show east a-4*↑n+11=10 by unfold east;unfold visit at h;omega]
    exact collided _ s (store true d v n) g
  have g := destination a b s d v n (by unfold visit at h;unfold distance;omega)
  exact past _ _ (result true d n) (store true d v n) g

theorem kept (a b : Nat) (s d : Bool) (v : Word) :
    let n := visit a b+1
    let z := store true d v n
    channel (Rule30.run (input a b s d v) (8*n)) (east b-4*↑n+11) z ∧
      z.length=v.length+12*n ∧ ∀w,store true d w n=z → w=v := by
  generalize h : visit a b+1=n
  -- Keep the storage term abstract throughout the verification.
  exact ⟨following a b s d v n h.symm,space true d v n,
    fun w p => retains true d w v n p⟩

def pinsAt (x : Row) := (x 9,x 10)

private def advance (p : Bool × Bool × Bool × Bool) :=
  (localRule p.1 p.2.1 p.2.2.1,localRule p.2.1 p.2.2.1 p.2.2.2)

private theorem moves (x : Row) (n : Nat) :
    pinsAt (Rule30.run x (n+1))=advance (block (Rule30.run x n)) := rfl

theorem routeNext (a b : Nat) (s d : Bool) (v : Word) :
    pinsAt (Rule30.run (input a b s d v) (8*visit a b+9))=
      if a<b then (!s,false) else if a=b then (s ^^ !d,d) else (d,!d) := by
  rw [show 8*visit a b+9=8*visit a b+8+1 by omega,moves,route]
  by_cases l : a<b
  · rw [if_pos l,if_pos l];cases s <;> rfl
  rw [if_neg l,if_neg l]
  split <;> cases s <;> cases d <;> rfl

def output (a b : Nat) (d : Bool) := if a<b then false else if a=b then d else !d

theorem conditional (a b : Nat) (s d : Bool) (v : Word) :
    Rule30.run (input a b s d v) (8*visit a b+9) 10=output a b d := by
  have g := congrArg Prod.snd (routeNext a b s d v)
  unfold output
  by_cases l : a<b
  · rw [if_pos l] at g ⊢;exact g
  rw [if_neg l] at g ⊢
  by_cases y : a=b
  · rw [if_pos y] at g ⊢;exact g
  rw [if_neg y] at g ⊢;exact g

def first (x : Row) (k : Nat) := latch x k=none ∧ valid (sample x k)=true

theorem timed (a b : Nat) (s d : Bool) (v : Word) (k : Nat) :
    first (input a b s d v) k ↔ k=visit a b := by
  constructor
  · rintro ⟨g,p⟩
    rcases Nat.lt_trichotomy k (visit a b) with h|h|h
    · rw [(fresh _ _ _ _ _).1 _ h] at p;contradiction
    · exact h
    rw [done _ _ _ _ _ h] at g
    contradiction
  rintro rfl
  exact ⟨waitingLatch _ _ _ _ _ (Nat.le_refl _),(fresh _ _ _ _ _).2.1⟩

theorem outputs (a b : Nat) (s d : Bool) (v : Word) :
    let x := input a b s d v
    ∃k,first x k ∧ ∀n,first x n →
      Rule30.run x (8*n+4) 4=answer a b s ∧
      Rule30.run x (8*n+9) 10=output a b d := by
  refine ⟨visit a b,(timed _ _ _ _ _ _).mpr rfl,?_⟩
  intro n h
  rw [(timed _ _ _ _ _ _).mp h]
  exact ⟨(fresh _ _ _ _ _).2.2,conditional _ _ _ _ _⟩

end Rule30.WriteChain.Strip.Head.Train.Compare
