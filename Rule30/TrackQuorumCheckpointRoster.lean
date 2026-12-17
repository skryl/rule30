import Rule30.TrackQuorumCheckpoint

/-! There is even a common subsequence of observation dates. On it,
every fixed divergent run eventually shares a memory with a member
of one finite family at every sampled date. The dates are selected
by comparing states of the family, without a halting oracle. -/
namespace Rule30.TrackQuorum.Checkpoint
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} (A : Trace α) (clock : Nat → Nat)
variable (g : Nat → Input) (k : Nat)

def Spread (i : Nat) :=
  ∀a b,a<b → b<k → ¬Same A clock (g a) (g b) i

def Inside (i : Nat) (z : Input) :=
  ∃a,a<k ∧ Same A clock z (g a) i

def Frequent :=
  (∀a,a<k → ¬stops (g a)) ∧ ∀N,∃i,N≤i ∧ Spread A clock g k i

def Roster := Frequent A clock g k ∧ ∀z,¬stops z →
  ∃N,∀i,N≤i → Spread A clock g k i → Inside A clock g k i z

variable {A clock g k} {n : Nat}

theorem room (h : Bound A clock n) (r : Frequent A clock g k) : k≤n := by
  classical
  by_cases l : k≤n
  · exact l
  obtain ⟨i,_,e⟩ := r.2 0
  obtain ⟨pool,b,x⟩ := h i
  obtain ⟨a,d,c,f,u⟩ := DFA.Predict.duplicate
    (fun j => A.memory (g j) (clock i)) b (fun j p => x _ (r.1 j (by omega)))
  exact False.elim (e a d c (by omega) u)

theorem more (r : Frequent A clock g k) (miss : ¬Roster A clock g k) :
    ∃u,Frequent A clock u (k+1) := by
  classical
  have e : ¬∀z,¬stops z → ∃N,∀i,N≤i → Spread A clock g k i → Inside A clock g k i z :=
    fun f => miss ⟨r,f⟩
  obtain ⟨z,u⟩ := Classical.not_forall.mp e
  obtain ⟨off,b⟩ := Classical.not_imp.mp u
  let y := fun i => if i=k then z else g i
  refine ⟨y,fun j h => ?_,fun N => ?_⟩
  · unfold y;split
    · exact off
    exact r.1 _ (by omega)
  have bad : ¬∀i,N≤i → Spread A clock g k i → Inside A clock g k i z :=
    fun f => b ⟨N,f⟩
  obtain ⟨i,v⟩ := Classical.not_forall.mp bad
  obtain ⟨l,f⟩ := Classical.not_imp.mp v
  obtain ⟨s,a⟩ := Classical.not_imp.mp f
  refine ⟨i,l,fun p q c d => ?_⟩
  unfold y
  rw [if_neg (by omega : p≠k)]
  by_cases t : q=k
  · rw [if_pos t]
    exact fun row => a ⟨p,by omega,Eq.symm row⟩
  rw [if_neg t]
  exact s _ _ c (by omega)

theorem roster (h : Bound A clock n) :
    ∃g k,k≤n ∧ Roster A clock g k := by
  classical
  apply Classical.byContradiction
  intro e
  have many (k : Nat) : ∃g,Frequent A clock g k := by
    induction k with
    | zero =>
      exact ⟨fun _ => ([],⟨0,0,0⟩),fun _ l => False.elim (by omega),
        fun N => ⟨N,Nat.le_refl _,fun _ _ _ l => False.elim (by omega)⟩⟩
    | succ k ih =>
      obtain ⟨g,r⟩ := ih
      exact more r (fun a => e ⟨g,k,room h r,a⟩)
  obtain ⟨_,r⟩ := many (n+1)
  exact Nat.not_succ_le_self _ (room h r)

theorem together (r : Roster A clock g k) (family : Nat → Input) (m : Nat)
    (d : ∀j,j<m → ¬stops (family j)) :
    ∃N,∀i,N≤i → Spread A clock g k i → ∀j,j<m → Inside A clock g k i (family j) := by
  induction m with
  | zero => exact ⟨0,fun _ _ _ _ l => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨N,v⟩ := ih (fun j l => d j (by omega))
    obtain ⟨M,u⟩ := r.2 _ (d m (by omega))
    refine ⟨N+M,fun i l b j a => ?_⟩
    by_cases e : j=m
    · subst j;exact u _ (by omega) b
    exact v i (by omega) b _ (by omega)

end Rule30.TrackQuorum.Checkpoint
