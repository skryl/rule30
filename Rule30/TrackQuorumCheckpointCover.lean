import Rule30.TrackQuorumCheckpointPeers

/-! A finite family of comparisons can recognize all large-X divergent
inputs along arbitrarily late dates whenever the many-to-many collision
property fails. At any sufficiently late date only a bounded number of
halting X values can pass the same comparisons before reporting. -/
namespace Rule30.TrackQuorum.Checkpoint
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

abbrev Book := List (Input × Badge)

variable {α : Type} (A : Trace α) (clock : Nat → Nat)

def Scarce (a : Input) (m N : Nat) :=
  ∀i,N≤i → Heavy (Group A clock a i live) 0 m → ¬Heavy (Group A clock a i stops) 0 m

variable {A clock} {m k n N : Nat} {g : Nat → Input}

theorem shortage (d : ∀j,j<k → live (g j)) (h : ¬∃a,Crowd A clock a) :
    ∃m N,∀j,j<k → Scarce A clock (g j) m N := by
  classical
  induction k with
  | zero => exact ⟨0,0,fun _ l => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨m,N,a⟩ := ih (fun i l => d i (by omega))
    have b : ¬∀v M,∃i,M≤i ∧ Heavy (Group A clock (g k) i live) 0 v ∧
        Heavy (Group A clock (g k) i stops) 0 v :=
      fun w => h ⟨g k,d k (by omega),w⟩
    obtain ⟨v,c⟩ := Classical.not_forall.mp b
    obtain ⟨M,e⟩ := Classical.not_forall.mp c
    refine ⟨m+v,N+M,fun j l i u f y => ?_⟩
    by_cases o : j=k
    · subst j
      exact e ⟨i,by omega,fewer f (by omega),fewer y (by omega)⟩
    exact a j (by omega) i (by omega) (fewer f (by omega)) (fewer y (by omega))

variable [DecidableEq α] (A clock)

def eligible (book : Book) (i : Nat) (z : Input) :=
  book.any fun e => test A clock e.1 i e.2 && decide (A.memory z (clock i)=A.memory e.1 (clock i))

def Limited (book : Book) (m N : Nat) :=
  ∀a c,(a,c)∈book → ∀i,N≤i → test A clock a i c=true → ¬Heavy (Group A clock a i stops) 0 m

variable {A clock} {book : Book}

theorem passes {z : Input} {i : Nat} : eligible A clock book i z=true ↔
    ∃a c,(a,c)∈book ∧ test A clock a i c=true ∧ Same A clock z a i := by
  simp [eligible,List.any_eq_true,Same]

theorem refineRoster (h : Correct A) (s : ∀j,j<k → Scarce A clock (g j) m N)
    (Q : Nat → Prop) (q : Often Q) :
    ∃(R : Nat → Prop) (D : Nat) (book : Book),Often R ∧ (∀i,R i → Q i) ∧
      book.length=k ∧ Limited A clock book m N ∧
      (∀z,live z → D≤z.2.x → ∃M,∀i,M≤i → R i →
        Inside A clock g k i z → eligible A clock book i z=true) := by
  induction k generalizing Q with
  | zero =>
    refine ⟨Q,0,[],q,fun _ y => y,rfl,fun _ _ e => False.elim (by contradiction),
      fun _ _ _ => ⟨0,fun i _ _ e => ?_⟩⟩
    obtain ⟨_,l,_⟩ := e
    omega
  | succ k ih =>
    obtain ⟨T,B,book,t,d,l,v,b⟩ := ih (fun j y => s j (by omega)) Q q
    obtain ⟨R,D,c,r,o,e,u⟩ := peers (clock:=clock) h (g k) m 0 T t
    refine ⟨R,B+D,(g k,c)::book,r,fun i a => d i (o i a),by rw [List.length_cons,l],
      fun a y f i z j => ?_,fun a y f => ?_⟩
    · rcases List.mem_cons.mp f with k'|k'
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj k'
        exact s k (by omega) i z (e i j)
      exact v a y k' i z j
    obtain ⟨M,w⟩ := b _ y (by omega)
    obtain ⟨L,j⟩ := u _ y (by omega)
    refine ⟨M+L,fun i x p g' => ?_⟩
    obtain ⟨a',l',g'⟩ := g'
    by_cases c' : a'=k
    · subst a'
      exact passes.mpr ⟨_,_,.head _,j i (by omega) p g',g'⟩
    obtain ⟨z,m,v,r,b⟩ := passes.mp (w i (by omega) (o i p) ⟨a',by omega,g'⟩)
    exact passes.mpr ⟨z,m,.tail _ v,r,b⟩

theorem cover (h : Bound A clock n) (ok : Correct A) (miss : ¬∃a,Crowd A clock a) :
    ∃(R : Nat → Prop) (D m N : Nat) (book : Book),Often R ∧ book.length≤n ∧
      Limited A clock book m N ∧
      (∀z,live z → D≤z.2.x → ∃M,∀i,M≤i → R i → eligible A clock book i z=true) := by
  obtain ⟨g,k,l,b⟩ := roster h
  obtain ⟨m,N,s⟩ := shortage b.1.1 miss
  obtain ⟨R,D,book,r,f,d,v,u⟩ := refineRoster ok s (Spread A clock g k) b.1.2
  refine ⟨R,D,m,N,book,r,Nat.le_trans (Nat.le_of_eq d) l,v,fun z a y => ?_⟩
  obtain ⟨T,x⟩ := u z a y
  obtain ⟨M,e⟩ := b.2 z a
  exact ⟨T+M,fun i w t => x i (by omega) t (e i (by omega) (f i t))⟩

end Rule30.TrackQuorum.Checkpoint
