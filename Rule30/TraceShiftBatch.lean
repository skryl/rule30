import Rule30.TraceShiftControl

/-!
On the one-cell orbit, any number of scheduled operations can all
preserve their targets. A single additional literal, or a single
diagnostic edit, makes every such operation toggle its target.
-/
namespace Rule30.TraceShift.Edge
open Counter (one tap)

theorem all_writes (n K : Nat) (l : Counter.start n≤K) :
    ∃ k, K≤k ∧ k<K+2^n ∧ ∀ i<n, record (run one) k i=false ∧
      record (run (armed k 1)) k i=true ∧ record (rewind k 1) k i=true := by
  obtain ⟨a,b,g,_⟩ := (words l (fun _ => false)).1
  refine ⟨K+a,by omega,by omega,?_⟩
  intro i hi
  have v : Counter.start n≤K+a := by omega
  have r := force (original _ 1) hi v (g i hi)
  exact ⟨r.1,r.2,(force (intervention _ 1) hi v (g i hi)).2⟩

def Recurrent (s : Int) := ∀ n, ∃ i≥n, side (tap i)=s

theorem recurrent : ∃ s, (s=0 ∨ s=1) ∧ Recurrent s := by
  by_cases v : Recurrent 0
  · exact ⟨0,Or.inl rfl,v⟩
  unfold Recurrent at v
  obtain ⟨m,l⟩ := Classical.not_forall.mp v
  refine ⟨1,Or.inr rfl,fun n => ⟨max m n,by omega,?_⟩⟩
  have z : side (tap (max m n))≠0 := fun e => l ⟨_,by omega,e⟩
  unfold side at *;omega

theorem program (s : Int) (n K : Nat) (l : Counter.start n≤K) (w : Nat → Bool) :
    ∃ k, K≤k ∧ k<K+2^n ∧ ∀ i<n, side (tap i)=s →
      record (run one) k i=w i ∧
      ∀ Y, Diff Y k s → data Y k i=w i ∧ record Y k i=true := by
  obtain ⟨a,b,g,_⟩ := (words l w).1
  refine ⟨K+a,by omega,by omega,?_⟩
  intro i hi e
  have v : Counter.start n≤K+a := by omega
  refine ⟨(old hi v).2.2.trans (g i hi),?_⟩
  intro Y h
  have r := guarded h e hi v
  exact ⟨r.1.trans (g i hi),r.2⟩

end Rule30.TraceShift.Edge
