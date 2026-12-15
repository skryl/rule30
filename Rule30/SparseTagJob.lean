import Rule30.SparseTagLinear
import Rule30.SparseTagHorizon

/-!
A first comparison carrying every bit of the input. Each !b in
the first copy is paired with b in the second, except that the
second copy is forced low at phase 3. Thus the comparison reports
exactly on a first-pass mark. Its first copy also serves the reader.
-/
namespace Rule30.SparseTag.Shared

open HiddenTile.Curtain (Query)

def band (n : Nat) := Preview.cover ((n+3)/4)
def room (n : Nat) := max (2*band n) (2*n)

theorem budget (n : Nat) :
    8≤band n ∧ n≤4*band n ∧ band n≤64*n+200 ∧
    2*n≤room n ∧ 2*band n≤room n ∧ room n≤8*band n := by
  have := Preview.fit ((n+3)/4)
  unfold room band
  omega

def second (q : Phase) : Bits → Bits
  | [] => []
  | b::bs => (if q.val=3 then false else b)::second (carry q) bs

theorem extent (q : Phase) (w : Bits) : (second q w).length=w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => rw [second,List.length_cons,ih,List.length_cons]

def payload (w : Bits) :=
  w.map (!·) ++ (second 0 w ++ List.replicate (room w.length-2*w.length) false)

theorem width (w : Bits) : (payload w).length=room w.length := by
  rw [payload,List.length_append,List.length_append,List.length_map,extent,List.length_replicate]
  have := budget w.length
  omega


theorem tally (q : Phase) (w : Bits) :
    (w.map (!·)).count true+(second q w).count true+(scan q w).flags.count true=w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    have h := ih (carry q)
    cases b <;> by_cases e : q.val=3 <;>
      simp [List.count_cons,second,scan,sample,e] <;> omega

def tail (w : Bits) := more (scan 0 w).phase (scan 0 w).queue
def plan (w : Bits) : List Query :=
  ⟨payload w,w.length⟩ :: HiddenTile.Curtain.questions (tail w)

theorem first (w : Bits) :
    (payload w).count true<w.length ↔ true∈(scan 0 w).flags := by
  have e (m : Nat) : (List.replicate m false).count true=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.count_cons,ih];rfl
  have h := tally 0 w
  rw [payload,List.count_append,List.count_append,e,←List.count_pos_iff]
  omega

theorem answer (w : Bits) :
    Reaches (startAt w) ↔ ∃ a∈plan w, a.reports := by
  rw [startAt,initial,coverage,plan]
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
  rw [HiddenTile.Curtain.any]
  exact or_congr (first w).symm Iff.rfl

theorem tailSize (w : Bits) :
    (tail w).flatten.length≤2*w.length+1 := by
  have a := Preview.moreSize (scan 0 w).phase (scan 0 w).queue
  have e := size 0 w
  simp only [Preview.total,List.flatMap_id] at a
  unfold tail
  omega


def length (w : Bits) := HiddenTile.Curtain.duration (plan w)

theorem cost (w : Bits) : length w ≤ 560000*band w.length := by
  have h := HiddenTile.Curtain.cost (tail w)
  have a := tailSize w
  have b := budget w.length
  rw [length,plan,HiddenTile.Curtain.duration]
  dsimp only
  rw [width]
  unfold HiddenTile.Curtain.time HiddenTile.Curtain.budget
  omega

end Rule30.SparseTag.Shared
