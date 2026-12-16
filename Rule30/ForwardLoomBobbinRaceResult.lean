import Rule30.ForwardLoomBobbinRaceCompile

/-! An arbitrary list of formulas on independent integer comparisons
writes the corresponding binary input for a fresh Bobbin execution.
At the following boundary the whole queue and command phase agree. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
open HiddenTile.Ivy.Fifo (Word line)

variable {ι : Type} {σ : ι → Nat} {n : Nat}

def start (n : Nat) (σ : ι → Nat) (gs : Program (ι × ι)) :=
  input n σ (compile gs)

def stage (n : Nat) (gs : Program (ι × ι)) := 2+cost n+rounds gs

def launched (n : Nat) (σ : ι → Nat) (gs : Program (ι × ι)) :=
  stamp (start n σ gs) (stage n gs)

def next (n : Nat) (σ : ι → Nat) (gs : Program (ι × ι)) :=
  stamp (start n σ gs) (stage n gs+1)

theorem filled (h : ∀i,σ i≤n) (gs : Program (ι × ι)) :
    read (start n σ gs) (launched n σ gs)=scan 0 (evaluate (order σ) gs) := by
  rw [launched,stage,start,thereafter h]
  exact launchAt _ _

theorem continued (h : ∀i,σ i≤n) (gs : Program (ι × ι)) (k : Nat) :
    line source (start n σ gs) (next n σ gs+k)=
      line source (evaluate (order σ) gs) (gs.length+k) := by
  apply follows
  · have e := congrArg State.write (filled h gs)
    rw [read,scan.write,show (0 : Digit)=phase 0 from rfl,scan.write,Nat.zero_add,
        evaluate,List.length_map] at e
    rw [next,stamp,←launched]
    exact e
  have a := produced (evaluate (order σ) gs) 0
  rw [Nat.zero_add,show line source (evaluate (order σ) gs) 0=evaluate (order σ) gs from rfl,
      show (evaluate (order σ) gs).length=gs.length from List.length_map _] at a
  rw [next,stamp,produced,←launched,filled h,a]
  rfl

theorem equivalent (h : ∀i,σ i≤n) (gs : Program (ι × ι)) :
    (∃t,line source (start n σ gs) t=[]) ↔
    ∃t,line source (evaluate (order σ) gs) t=[] := by
  constructor
  · rintro ⟨t,e⟩
    refine ⟨gs.length+t,?_⟩
    rw [←continued h,Nat.add_comm]
    exact blank _ t _ e
  rintro ⟨t,e⟩
  refine ⟨next n σ gs+t,?_⟩
  rw [continued h,Nat.add_comm]
  exact blank _ t _ e

/-- The compilation is independent of the assignment after the races
have been replaced by their measured values. This theorem quantifies
over all later commands, including the constant empty tail. -/
theorem same (h : ∀i,σ i≤n) (gs : Program (ι × ι)) {u : Word}
    (e : evaluate (order σ) gs=u) (k : Nat) (l : u.length≤k) :
    line source (start n σ gs) (next n σ gs+(k-u.length))=line source u k := by
  have d : gs.length=u.length := by rw [←e,evaluate,List.length_map]
  rw [continued h,e,d,Nat.add_sub_of_le l]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
