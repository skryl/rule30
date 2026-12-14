import Rule30.CompassSweepStage

/-!
The list of addresses is used to verify the observed trace. It is
computed here from the rank, and separately by physical recursion
in the return detector.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (index)

def zeros (n k : Nat) := (List.range k).filter (fun i => !n.testBit i)
def path (n : Nat) := zeros n (target n+1)
def depth (n : Nat) := (zeros n (target n)).length

theorem more (n k : Nat) :
    zeros n (k+1)=zeros n k ++ if n.testBit k then [] else [k] := by
  cases e : n.testBit k <;> simp [zeros,List.range_succ,e]

theorem empty {n k : Nat} (h : k≤index n) : zeros n k=[] := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    rw [more,ih (by omega),small (by omega),if_pos rfl];rfl

theorem addresses (n i : Nat) : i ∈ path n ↔ i≤target n ∧ n.testBit i=false := by
  simp [path,zeros,Nat.lt_succ_iff]

theorem length (n : Nat) : (path n).length=depth n+1 := by
  rw [path,more,(valid n).1,if_neg (by decide),List.length_append];rfl

theorem singleton {n j : Nat} (h : j=index n) (p : j=target n) :
    path n=[j] := by
  rw [path,←p,more,empty (Nat.le_of_eq h),zero h,if_neg (by decide)];rfl

theorem reduced {n j : Nat} (h : j=index n) {k : Nat} (v : j<k) :
    zeros n k=j :: zeros (n+2^j) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases p : j=k
    · rw [←p,empty (Gray.promoted h).1,more,empty (Nat.le_of_eq h),zero h,if_neg (by decide)];rfl
    rw [more,more,ih (by omega),Gray.bitShift h,decide_eq_false (by omega),Bool.xor_false]
    rfl

theorem descend {n j : Nat} (h : j=index n) (p : j<target n) :
    path n=j :: path (n+2^j) ∧ depth n=depth (n+2^j)+1 := by
  rw [path,path,depth,depth,promote h p,reduced h (by omega : j<target n+1),reduced h p]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Sweep
