import Rule30.CompassSweepDepth

/-!
A fresh write at k+1 raises that record to one. Until the first
subsequent target k, all targets are strictly below k. In particular
both operands of the later test survive every intervening command.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (state)

def crest (n k : Nat) := blank n (k+1) ∧ target n=k+1
def valley (n k : Nat) := blank n (k+2) ∧ n.testBit (k+1)=true ∧ n.testBit k=false
def wait (n k m : Nat) :=
  (∀ i≤m, valley (label n i) k) ∧ (∀ i<m, target (label n i)<k) ∧ target (label n m)=k

theorem fall {n k : Nat} (h : crest n k) :
    (state n).record (k+1)=false ∧ (state n).record k=true ∧ valley (step n) k := by
  obtain ⟨u,v,_,_⟩ := after h.1 h.2
  have a := h.1 (k+1) (by omega)
  rw [Gray.record,Gray.record,a,u,h.1 (k+1+1) (by omega)]
  exact ⟨rfl,rfl,rises h.1,by rw [lower (Nat.le_of_eq h.2.symm),a];rfl,v⟩

theorem operands {n k : Nat} (h : valley n k) :
    (state n).record (k+1)=true ∧ (state n).record k=true ∧ target n≤k := by
  have a := h.1 (k+2) (by omega)
  rw [Gray.record,Gray.record,h.2.1,h.2.2,a]
  exact ⟨rfl,rfl,minimal h.2.2 a⟩

theorem preserve {n k : Nat} (h : valley n k) (v : target n<k) : valley (step n) k :=
  ⟨under h.1 (by omega),by rw [upper (by omega),h.2.1],by rw [upper v,h.2.2]⟩

theorem later {n k : Nat} (h : valley n k) : ∃ m, wait n k m := by
  obtain ⟨r,e⟩ := again n k
  induction r generalizing n with
  | zero =>
    exact ⟨0,fun i hi => by rw [show i=0 by omega];exact h,fun i hi => by omega,e⟩
  | succ r ih =>
    by_cases f : target n=k
    · exact ⟨0,fun i hi => by rw [show i=0 by omega];exact h,fun i hi => by omega,f⟩
    have a := (operands h).2.2
    have b : target n<k := by omega
    obtain ⟨m,p,u,v⟩ := ih (preserve h b) e
    refine ⟨m+1,?_,?_,v⟩
    · intro i hi
      cases i with
      | zero => exact h
      | succ i => exact p _ (by omega : i≤m)
    intro i hi
    cases i with
    | zero => exact b
    | succ i => exact u _ (by omega : i<m)

theorem uses {n k : Nat} (h : crest n k) :
    ∃ m, wait (step n) k m ∧
      ∀ i≤m, (state (label (step n) i)).record (k+1)=(!(state n).record (k+1)) ∧
        (state (label (step n) i)).record k=(state n).record k := by
  obtain ⟨a,b,v⟩ := fall h
  obtain ⟨m,w⟩ := later v
  refine ⟨m,w,?_⟩
  intro i hi
  rw [a,b]
  have p := operands (w.1 i hi)
  exact ⟨p.1,p.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Sweep
