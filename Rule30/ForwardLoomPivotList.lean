import Rule30.ForwardLoomPivotGap

/-! Descend in the first index and ascend in the second. This is
precisely increasing order for the shared timing constraints. -/
namespace Rule30.ForwardLoom.Pivot
open Dial (Trial series seriesAt seriesClear ofSeries)

def trial (n i j : Nat) : Trial := ⟨order n i j,initial n i (tail n i j)+budget n,false⟩
def row (n i : Nat) := series (trial n i) i
def trials (n : Nat) : Nat → List Trial
  | 0 => []
  | k+1 => row n (k+1)++trials n k

variable (n : Nat) {i j k : Nat}

theorem contains (b : j<i) (l : i≤k) : trial n i j∈trials n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [trials,List.mem_append]
    rcases Nat.lt_or_eq_of_le l with e|rfl
    · exact .inr (ih (by omega))
    exact .inl (seriesAt _ b)

theorem member {a : Trial} (e : a∈trials n k) :
    ∃i j,i≤k ∧ j<i ∧ a=trial n i j := by
  induction k with
  | zero => simp [trials] at e
  | succ k ih =>
    rw [trials,List.mem_append] at e
    rcases e with d|d
    · obtain ⟨r,f,g⟩ := ofSeries d
      exact ⟨k+1,r,by omega,f,g⟩
    obtain ⟨r,t,f,g,v⟩ := ih d
    exact ⟨r,t,by omega,g,v⟩

theorem clearRow (l : i≤n) : Dial.clear (row n i) (Spark.rank (index n)) := by
  unfold row
  apply seriesClear
  · intro j b
    have := small n l b
    exact ⟨show order n i j+4≤Spark.rank (index n) by unfold Spark.rank;omega,
      physical n l b⟩
  exact fun _ _ b => colOrder n i b

theorem clear (l : k≤n) : Dial.clear (trials n k) (Spark.rank (index n)) := by
  induction k with
  | zero => simp [trials,Dial.clear]
  | succ k ih =>
    rw [trials]
    apply Dial.join (clearRow n l) (ih (by omega))
    intro a u c v
    obtain ⟨j,b,rfl⟩ := ofSeries u
    obtain ⟨r,q,e,_,rfl⟩ := member n v
    exact rowOrder n (k:=q) l b (by omega : r<k+1)

end Rule30.ForwardLoom.Pivot
