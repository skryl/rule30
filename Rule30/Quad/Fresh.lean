import Rule30.Quad.Packed

/-!
One early computed sample controls a bit outside the initial patch.
Four rounds later that site and the returning carrier enter an AND.
The two earlier trajectories agree on the entire carrier at this read.
Resetting only the distant site changes the sample and the signal sent
back to the station. The unmodified trajectory uses no edits.
-/
namespace Rule30.Quad.Fresh
open Packet
open Station (Ready seed)
open Compact (processor Suffix)
open Center.Reverse (word short)
open Center (word_bit)
open ReturnMemory (Out outgoing)

def start := seed processor true 132
def assign (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

def continueAt (b : Bool) := assign (run start 35) 1 b
def revisit (b : Bool) := run (continueAt b) 1053

def snapshot (b : Bool) : Nat := if b then 0xbacf6d1a9 else 0xa96f6d1a9

theorem blank (i : Int) (hi : i>21) : start i=false := by
  rw [start,seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Station.payload true 132 < 2^21 by decide)
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

private theorem first : Compact.sampleWord (Station.payload true 132) = 0xf31db507c439e2 :=
  by decide +kernel

theorem observed : run start 35 1=false := by
  have z := (Compact.exposure (Station.prepared processor true 132) (Compact.initial true 132)).2
  rw [first] at z
  exact (z 0).symm.trans (by decide)

theorem original : revisit false = run start 1088 := by
  have e : continueAt false=run start 35 := by
    funext i
    rw [continueAt,assign]
    split
    · subst i;exact observed.symm
    rfl
  rw [revisit,e,←run_add]

theorem one_change (i : Int) : continueAt true i ≠ run start 35 i ↔ i=1 := by
  rw [continueAt,assign]
  by_cases hit : i=1
  · simp [hit,observed]
  simp [hit]

private theorem changed (b : Bool) :
    Compact.AtRead (continueAt b) ∧ Suffix (continueAt b) 1 (0xf31db507c439e2+b.toNat) := by
  obtain ⟨p,s⟩ := Compact.exposure (Station.prepared processor true 132) (Compact.initial true 132)
  rw [first] at s
  constructor
  · intro i
    rw [continueAt,assign,if_neg (by omega)]
    exact p i
  intro i
  rw [continueAt,assign]
  cases i with
  | zero =>
    rw [if_pos (by decide)]
    cases b <;> decide
  | succ i =>
    rw [if_neg (by omega),Nat.testBit_succ]
    have e : (0xf31db507c439e2+b.toNat)/2=0xf31db507c439e2/2 := by cases b <;> decide
    rw [e,←Nat.testBit_succ]
    exact s _

def archived (b : Bool) :=
  Compact.history (Compact.fromSample (0xf31db507c439e2+b.toNat)) 3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem exact_read (b : Bool) :
    agree 36 (archived b) (snapshot b)=true := by cases b <;> decide +kernel

theorem loaded (b : Bool) :
    Ready (revisit b) processor true ∧ Has (revisit b) 1 36 (snapshot b) := by
  obtain ⟨q,s⟩ := (changed b).1.finish (changed b).2
  have h := q.forever 3
  have a := Compact.epochs q s 3
  rw [←run_add] at h a
  have z : Has (revisit b) 1 36 (snapshot b) :=
    (a.cut 36).replace (Nat.le_refl _) (exact_read b)
  have e : word (revisit b) 1 13=4521 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<13
    · rw [word_bit _ _ hi,←z i (by omega)]
      have same : ∀ b : Bool, ∀ i : Fin 13,
          (snapshot b).testBit i.val = (4521:Nat).testBit i.val := by decide +kernel
      exact same b ⟨_,hi⟩
    have u := Nat.pow_le_pow_right (show 0<2 by decide) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) u),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 4521<2^13 by decide) u)]
  refine ⟨⟨h.left,?_⟩,z⟩
  rw [Out,Center.Cycle.Member,Int.zero_add,e]
  decide +kernel

theorem fresh (b : Bool) : revisit b 3=false ∧ revisit b 26=(!b) := by
  have s := (loaded b).2
  exact ⟨(s 2 (by decide)).symm.trans (by cases b <;> decide),
    (s 25 (by decide)).symm.trans (by cases b <;> decide)⟩

end Rule30.Quad.Fresh
