import Rule30.GridRevisitAlarm
import Rule30.HiddenTileTurnLogic
import Rule30.HiddenTileUnequal

/-!
An unrestricted equality instruction. The installer offers a packet
for each ordered pair of positions of a padded word. The pair's bit
specifies equality. No population calculation is needed at installation.
The generated comparison either applies an arbitrary unary function
to the preceding physical register or resets to the selected default.
-/
namespace Rule30.Grid.Revisit.Threshold.Equality
open HiddenTile

def pad (w : List Bool) (k : Nat) :=
  w ++ List.replicate w.length true ++ List.replicate (2*k) false

def equalPairs (u : List Bool) :=
  (Balance.pairs u u).map (fun b => true ^^ b)

theorem size (w : List Bool) (k : Nat) :
    (pad w k).length=2*(w.length+k) ∧
    (pad w k).count true=w.count true+w.length := by
  simp only [pad,List.length_append,List.length_replicate,List.count_append]
  constructor
  · omega
  simp [List.count_replicate]

private theorem halves (a b : Nat) :
    2*(a*b+b*a)≤(a+b)*(a+b) ∧
    (2*(a*b+b*a)<(a+b)*(a+b) ↔ a≠b) := by
  refine ⟨?_,Balance.compare a b⟩
  by_cases e : a=b
  · subst b
    simp only [Nat.mul_add,Nat.add_mul]
    omega
  exact Nat.le_of_lt ((Balance.compare a b).mpr e)

theorem width (w : List Bool) (k : Nat) :
    (equalPairs (pad w k)).length=4*((w.length+k)*(w.length+k)) := by
  rw [equalPairs,List.length_map,Balance.pairSize,(size w k).1]
  rw [Nat.mul_assoc,Nat.mul_left_comm (w.length+k) 2]
  omega

def floor (n k : Nat) := 2*((n+k)*(n+k))

theorem count (w : List Bool) (k : Nat) :
    floor w.length k≤(equalPairs (pad w k)).count true ∧
    (floor w.length k<(equalPairs (pad w k)).count true ↔ w.count true≠k) := by
  let u := pad w k
  have g := List.count_le_length (a:=true) (l:=u)
  have h := halves (u.length-u.count true) (u.count true)
  have q := size w k
  change u.length=_ ∧ u.count true=_ at q
  have z : u.length*u.length=4*((w.length+k)*(w.length+k)) := by
    rw [q.1,Nat.mul_assoc,Nat.mul_left_comm (w.length+k) 2]
    omega
  rw [Nat.sub_add_cancel g,z] at h
  change floor w.length k≤(equalPairs u).count true ∧
    (floor w.length k<(equalPairs u).count true ↔ _)
  rw [equalPairs,Balance.opposite,Balance.pairSize,Balance.pairCount,z]
  unfold floor
  omega

structure Test where
  word : List Bool
  expected : Nat
  pass : Bool → Bool
  fail : Bool

def Test.next (q : Test) (b : Bool) :=
  if q.word.count true=q.expected then q.pass b else q.fail

def Test.job (q : Test) : Job :=
  ⟨equalPairs (pad q.word q.expected),floor q.word.length q.expected,
    Turn.describe (fun b => q.pass b ^^ !q.fail),!q.fail⟩

theorem Test.valid (q : Test) : q.job.valid := (count q.word q.expected).1

theorem Test.action (q : Test) (b : Bool) : q.job.step b=q.next b := by
  have h := count q.word q.expected
  unfold Test.next Job.step Job.result Job.count Job.out Test.job
  dsimp only
  rw [Turn.universal]
  by_cases z : q.word.count true=q.expected
  · rw [if_pos z,show (equalPairs (pad q.word q.expected)).count true=
      floor q.word.length q.expected by omega]
    simp only [Nat.lt_add_right_iff_pos]
    cases q.pass b <;> cases q.fail <;> simp
  rw [if_neg z,decide_eq_true (by have := h.2.mpr z;omega)]
  cases q.fail <;> decide

def result (b : Bool) : List Test → Bool
  | [] => b
  | a::rs => result (a.next b) rs

theorem valid (rs : List Test) : Finite.valid (rs.map Test.job) := by
  intro a ha
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
  exact q.valid

theorem eval (b : Bool) (rs : List Test) :
    Finite.eval b (rs.map Test.job)=result b rs := by
  induction rs generalizing b with
  | nil => rfl
  | cons a rs ih =>
    rw [List.map_cons,Finite.eval,Test.action,ih,result]

/-- Each input word specifies tests. The first bit initializes the
register. The monitor continuously checks one fixed spatial pattern. -/
theorem alarm (f : List Bool → List Test) (w : List Bool) (b : Bool) :
    Register.detector.eventually
        ((Finite.code (fun u => (f u).map Test.job)).row (b::w)) ↔
      result b (f w)=true := by
  have h := Finite.correct (fun u => (f u).map Test.job) w b (valid (f w))
  constructor
  · rintro ⟨t,g⟩
    rw [←eval]
    exact ((h t).mp g).2
  intro q
  rw [←eval] at q
  exact ⟨_,(h _).mpr ⟨rfl,q⟩⟩

end Rule30.Grid.Revisit.Threshold.Equality
