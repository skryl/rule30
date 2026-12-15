import Rule30.SparseTagPackets

/-!
One fixed detector and one explicit finite-patch encoder for every
input of the sparse table. The observer checks one 13-bit word at
a fixed address on every tick. Evaluation inside the encoder uses
a finite sweep, routing and the pairwise XORs within each field.
Neither halting nor a population test occurs in the encoding.
-/
namespace Rule30.SparseTag

open HiddenTile.Balance (belowHalf minority detector arrival firstAt)

def tests (xs : Bits) : Records := xs.map fun b => [true,b]

theorem literals (xs : Bits) : balanced (tests xs) ↔ true∉xs := by
  have h (b : Bool) : value [true,b]=0 ↔ true≠b := by cases b <;> decide
  induction xs with
  | nil => simp [balanced,tests]
  | cons b bs ih =>
    rw [tests,List.map_cons,balanced,List.forall_mem_cons,h,List.mem_cons,not_or]
    exact and_congr Iff.rfl ih

def more (q : Phase) (xs : Line) : Records :=
  if q.val%7=0 then fields (q.val==0) (pieces xs)
  else tests (read q xs).flags

theorem coverage (q : Phase) (xs : Line) : Live q xs ↔ ¬balanced (more q xs) := by
  rw [more]
  split
  · rename_i e
    rw [grouped]
    have h : gate (turn (q.val==0))=q := by
      rcases (by omega : q.val=0 ∨ q.val=7) with u|u <;> rw [u] <;> exact Fin.ext u.symm
    exact (by simpa only [h] using decideLine (turn (q.val==0)) xs)
  rename_i e
  rw [unaligned _ e,literals]
  simp

def questions (w : Bits) :=
  let r := scan 0 w
  tests r.flags++more r.phase r.queue

def data (w : Bits) := tables (questions w)


def code : Encoding where
  left := belowHalf.left
  right := belowHalf.right
  start w := belowHalf.start (data w)
  data w := belowHalf.data (data w)

theorem combine (xs ys : Records) :
    balanced (xs++ys) ↔ balanced xs ∧ balanced ys :=
  List.forall_mem_append

theorem answer (w : Bits) :
    Reaches (CTS.initial program w) ↔ 2*(data w).count true<(data w).length := by
  rw [data,any,initial,coverage]
  dsimp only [questions]
  rw [combine,literals]
  exact ⟨fun h k => h.elim k.1 (fun n => n k.2),by
    intro h
    by_cases t : true∈(scan 0 w).flags
    · exact .inl t
    exact .inr fun z => h ⟨t,z⟩⟩

theorem correct (w : Bits) :
    Reaches (CTS.initial program w) ↔ detector.eventually (code.row w) :=
  (answer w).trans (minority (data w)).symm

theorem whenFirst (w : Bits) (t : Nat) :
    firstAt (code.row w) t ↔ Reaches (CTS.initial program w) ∧ t=arrival (data w) := by
  let k := ((data w).length+1)/2
  have e : (data w).count true<k ↔ Reaches (CTS.initial program w) := by
    rw [answer]
    unfold k
    omega
  change firstAt ((HiddenTile.Balance.code k).row (data w)) t ↔ _
  rw [HiddenTile.Balance.reading,e]

end Rule30.SparseTag
