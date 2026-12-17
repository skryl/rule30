import Rule30.TrackQuorumDFA

/-! A single finite word forces every run out of its waiting states,
including machines that can enter a permanent silent region. -/
namespace Rule30.TrackQuorum.DFA
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {α : Type} {M : Reader α} {pool s : List α} {n : Nat}

def budget (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => budget n k + (n-k)

theorem formula {k : Nat} (b : k≤n) : 2*budget n k + k*k = 2*n*k+k := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    have a := ih (by omega)
    rw [budget,Nat.mul_add,Nat.add_mul k 1,Nat.mul_add k k 1,
      Nat.mul_add (2*n) k 1]
    simp only [Nat.mul_one,Nat.one_mul]
    omega

theorem triangular (n : Nat) : 2*budget n n = n*(n+1) := by
  have a := formula (n:=n) (k:=n) (by omega)
  rw [Nat.mul_assoc 2 n n] at a
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem waiting (M : Reader α) (s : List α) :
    ∃u : List α,u.Nodup ∧ u.length≤s.length ∧ ∀q,q∈u ↔ q∈s ∧ Live M q := by
  classical
  obtain ⟨u,h,l,m⟩ := thin (s.filter (fun q => decide (Live M q)))
  exact ⟨u,h,Nat.le_trans l (List.length_filter_le _ _),fun q => by simp [m]⟩

theorem reduce {q : α} {v : List Bool} (m : q∈s) (e : ¬Live M (walk M q v)) :
    ∃u : List α,u.Nodup ∧ u.length≤s.length-1 ∧ (∀x∈u,Live M x) ∧
      ∀x∈s,Live M (walk M x v) → walk M x v∈u := by
  classical
  obtain ⟨u,h,l,b⟩ := waiting M ((s.erase q).map fun x => walk M x v)
  rw [List.length_map,List.length_erase_of_mem m] at l
  refine ⟨u,h,l,fun x a => ((b x).mp a).2,?_⟩
  intro x a f
  have g : x≠q := fun p => e (p ▸ f)
  exact (b _).mpr ⟨List.mem_map.mpr ⟨x,(List.mem_erase_of_ne g).mpr a,rfl⟩,f⟩

/-- When fewer than k states survive, charge only the smaller budget.
Otherwise follow a shortest escape, discard its origin and merge duplicates. -/
theorem shrink (cap : Covers M pool) (bound : pool.length≤n)
    (k : Nat) (h : s.Nodup) (all : ∀x∈s,Live M x) (l : s.length≤k) :
    ∃w : List Bool,w.length≤budget n k ∧ ∀q∈s,¬Wait M q w := by
  induction k generalizing s with
  | zero =>
    refine ⟨[],Nat.zero_le _,fun q m => ?_⟩
    have := List.length_pos_of_mem m
    omega
  | succ k ih =>
    rw [budget]
    by_cases a : s.length≤k
    · obtain ⟨w,d,e⟩ := ih h all a
      exact ⟨w,by omega,e⟩
    obtain ⟨q,b,v,e,z⟩ := escape cap h all (by omega)
    obtain ⟨u,j,c,t,p⟩ := reduce b e
    obtain ⟨w,d,f⟩ := ih j t (by omega)
    refine ⟨v++w,by rw [List.length_append];omega,fun x m g => ?_⟩
    have r := Wait.after (v:=v) g
    exact f _ (p x m r.initial) r

theorem danger (cap : Covers M pool) (bound : pool.length≤n) :
    ∃w : List Bool,w.length≤budget n n ∧ ∀q,¬Wait M q w := by
  obtain ⟨s,h,l,a⟩ := waiting M pool
  obtain ⟨w,d,f⟩ := shrink cap bound n h (fun x m => ((a x).mp m).2) (by omega)
  exact ⟨w,d,fun q g => f q ((a q).mpr ⟨cap _ g.initial,g.initial⟩) g⟩

end Rule30.TrackQuorum.DFA
