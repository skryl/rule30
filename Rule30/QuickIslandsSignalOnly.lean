import Rule30.QuickIslandsSignalEdit

/-! A single register intervention changes just the actual
answer ticks at site 1. Includes the entire past and every
window crossing the edit, for programs of arbitrary duration. -/
namespace Rule30.Quick.Islands.Signal

variable {P : Plan} {u : Row} {v : Bool} {i : Nat} {X : Nat → Row}

def reply (P : Plan) (i t : Nat) :=
  ∃ k,i≤k ∧ (P k).second=true ∧ t=240*k+78

theorem only (h : State (rail P 0) v u) (a : series P (result P v i) X) (t : Nat) :
    X t 1≠run u t 1 ↔ reply P i t := by
  have b (k e : Nat) (l : e<240) :
      X (240*k+e) 1≠run u (240*k+e) 1 ↔ i≤k ∧ (P k).second=true ∧ e=78 := by
    rw [(a k e l).1,(normal h k e l).1,result]
    by_cases q : k<i
    · rw [if_pos q]
      exact iff_of_false (fun y => y rfl) (fun y => by omega)
    rw [if_neg q,exclusive]
    exact ⟨fun x => ⟨by omega,x⟩,fun x => x.2⟩
  constructor
  · intro e
    have c := (b (t/240) (t%240) (by omega)).mp (by rwa [Nat.div_add_mod])
    exact ⟨_,c.1,c.2.1,by omega⟩
  rintro ⟨k,s,y,rfl⟩
  exact (b k 78 (by decide)).mpr ⟨s,y,rfl⟩

theorem identical (h : State (rail P 0) v u) (a : series P (result P v i) X) (t : Nat) :
    announced X t=announced (run u) t := by
  apply Bool.eq_iff_iff.mpr
  rw [parse a,parse (normal h)]

theorem alternative (h : State (rail P 0) v u) (a : series P (result P v i) X)
    (t : Nat) (b : Bool) :
    message X t b ↔ message (run u) t (if t<240*i then b else !b) := by
  rw [frames a,frames (normal h)]
  apply exists_congr
  intro k
  by_cases e : t=240*k+73
  · by_cases q : (P k).second=true
    · by_cases l : k<i
      · rw [result,if_pos l,if_pos (by omega)]
      rw [result,if_neg l,if_neg (by omega),Op.report,Op.report,q]
      cases (P k).first <;> cases reg P v k <;> cases b <;> simp
    simp [q]
  simp [e]

open Tag

theorem all_input (d : Layout) (w : Tape) (i t : Nat) :
    switched (d.install w) (240*i) t 1≠run (d.install w) t 1 ↔ reply (d.plan w) i t := by
  rw [d.same_row]
  exact only (placed _ _) (edit (placed _ _) i) t

theorem all_written (d : Layout) (w : Tape) (q : (d.plan w i).second=false) (t : Nat) :
    switched (d.install w) (240*i+60) t 1≠run (d.install w) t 1 ↔ reply (d.plan w) i t := by
  rw [d.same_row]
  exact only (placed _ _) (post_write (placed _ _) q) t

end Rule30.Quick.Islands.Signal
