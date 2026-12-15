import Rule30.CompassBellCrestGridSeriesPorts

/-!
At one fixed height and threshold, independently enabling a
single earlier physical site advances the first reporting command
by one stage. All later sites remain enabled throughout.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

def suffix (h k : Nat) : Bank where
  h := h
  n := top h
  mask := List.replicate (min k (top h)) false++List.replicate (top h-k) true
  bound := Nat.le_refl _
  shape := by rw [List.length_append,List.length_replicate,List.length_replicate];omega

theorem suffixIndex (h k : Nat) : (suffix h k).index=min k (top h) := by
  have y (n m : Nat) : lead (List.replicate n false++List.replicate m true)=n := by
    induction n with
    | zero => cases m <;> rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,lead,ih]
  exact y _ _

theorem suffixBit (h k i : Nat) :
    (suffix h k).mask[i]?=some true ↔ k≤i ∧ i<top h := by
  simp only [suffix,List.getElem?_append,List.getElem?_replicate,List.length_replicate]
  by_cases p : i<min k (top h)
  · rw [if_pos p,if_pos p];simp;omega
  rw [if_neg p]
  split <;> simp <;> omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank suffix suffixIndex suffixBit command)
abbrev lastSlot := Bell.Crest.Scan.Split.Grid.Series.top

theorem featured (h k i : Nat) :
    sensor h i∈(sites (suffix h k)).map (secondPort .gt) ↔
      i=lastSlot h ∨ k≤i ∧ i<lastSlot h := by
  rw [show sensor h i=sensor (suffix h k).h i from rfl,visible,suffixBit];rfl

theorem earlier {h k : Nat} (l : k<lastSlot h) :
    layout (suffix h k)=flip (layout (suffix h (k+1))) (sensor h k) := by
  funext i
  by_cases g : i=sensor h k
  · subst i
    have p : sensor h k≠firstPort .gt (first (suffix h k)) := Ne.symm (separate _ _ _)
    have q : sensor h k≠firstPort .gt (first (suffix h (k+1))) := Ne.symm (separate _ _ _)
    simp only [flip,trial,if_true,layout,ridge,p,q,false_or,featured]
    rw [if_pos (by omega),if_neg (by omega)]
  rw [flip,trial,if_neg g]
  have e : i∈(sites (suffix h k)).map (secondPort .gt) ↔
      i∈(sites (suffix h (k+1))).map (secondPort .gt) := by
    by_cases y : ∃ j,i=sensor h j
    · obtain ⟨j,rfl⟩ := y
      have u : j≠k := fun z => g (by rw [z])
      rw [featured,featured];omega
    have v (s : Nat) : i∉(sites (suffix h s)).map (secondPort .gt) := by
      intro t
      obtain ⟨_,m,rfl⟩ := List.mem_map.mp t
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
      exact y ⟨a.m,rfl⟩
    exact iff_of_false (v _) (v _)
  have w : first (suffix h k)=first (suffix h (k+1)) := rfl
  simp only [layout,ridge,e,w]

theorem chosen {h k : Nat} (l : k<lastSlot h) :
    Watched.Control.First (code.row (suffix h k).seed) (13*Bell.Crest.Scan.Split.Grid.Series.command h k+11) := by
  have q : (suffix h k).index=k := by rw [suffixIndex];exact Nat.min_eq_left (by exact Nat.le_of_lt l)
  have p : (suffix h k).hit := by rw [Bank.hit,q];exact l
  have z := yes p
  rw [Bank.testAt,q] at z
  rw [installed];exact z

theorem noneChosen (h : Nat) :
    ¬Watched.alarm.eventually (code.row (suffix h (lastSlot h)).seed) := by
  rw [installed,verdict,Bank.hit,suffixIndex]
  change ¬min (lastSlot h) (lastSlot h)<lastSlot h
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
