import Rule30.TrackQuorumCheckpointCover

/-! A terminating decision search from the finite comparisons.
All parameters of the search are finite or functions supplied by
the proposed detector and clock. The proof that the search returns
does not require computing a safe subsequence of checkpoints. -/
namespace Rule30.TrackQuorum.Checkpoint
open Two.CM (Table State Terminates)
open DFA.Predict (duplicate Decides)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {α : Type} [DecidableEq α] (A : Trace α) (clock : Nat → Nat)

def pad (z : Input) (D j : Nat) := DFA.Pad.pad z.1 z.2 (D+j)

def clear (z : Input) (i : Nat) :=
  (List.range (clock i)).all fun j => !(A.report z j)

def batch (book : Book) (D L : Nat) (z : Input) (i : Nat) :=
  (List.range (L+1)).all fun j =>
    let y := pad z D j
    clear A clock y i && eligible A clock book i y

def decideAt (book : Book) (D L N : Nat) (p : Table) (s : State) (i : Nat) : Option Bool :=
  if A.report (p,s) i then some true else
  if N≤i ∧ batch A clock book D L (p,s) i=true then some false else none

variable {A clock} {book : Book} {m N D L i : Nat} {z : Input} {R : Nat → Prop}

theorem padded (z : Input) (D j : Nat) : stops (pad z D j) ↔ stops z :=
  DFA.Pad.identical ..

theorem index (z : Input) (D j : Nat) : (pad z D j).2.x=z.2.x+(D+j) :=
  DFA.Pad.amount ..

omit [DecidableEq α] in
theorem clear_iff : clear A clock z i=true ↔ Clear A z (clock i) := by
  simp [clear,Clear]

theorem checks : batch A clock book D L z i=true ↔
    ∀j,j≤L → Clear A (pad z D j) (clock i) ∧ eligible A clock book i (pad z D j)=true := by
  simp only [batch,List.all_eq_true,List.mem_range,Bool.and_eq_true,clear_iff,Nat.lt_succ_iff]

theorem budget (h : Limited A clock book m N) (d : N≤i) :
    ∃xs : List Nat,xs.length≤book.length*m ∧
      ∀z,stops z → Clear A z (clock i) → eligible A clock book i z=true → z.2.x∈xs := by
  classical
  induction book with
  | nil =>
    refine ⟨[],Nat.zero_le _,fun z _ _ b => ?_⟩
    obtain ⟨_,_,e,_⟩ := passes.mp b
    contradiction
  | cons e book ih =>
    obtain ⟨a,c⟩ := e
    obtain ⟨ys,l,g⟩ := ih (fun p q b => h p q (.tail _ b))
    have one : ∃us : List Nat,us.length≤m ∧
        (test A clock a i c=true → ∀z,Group A clock a i stops z → z.2.x∈us) := by
      by_cases e : test A clock a i c=true
      · obtain ⟨us,y⟩ := Classical.not_forall.mp (h a c (.head _) i d e)
        obtain ⟨b,r⟩ := Classical.not_imp.mp y
        exact ⟨us,by omega,fun _ z v => b z v (Nat.zero_le _)⟩
      exact ⟨[],Nat.zero_le _,fun u => False.elim (e u)⟩
    obtain ⟨us,f,b⟩ := one
    refine ⟨us++ys,by rw [List.length_append,List.length_cons,Nat.succ_mul];omega,
      fun z v u r => ?_⟩
    obtain ⟨p,q,e,w,y⟩ := passes.mp r
    rcases List.mem_cons.mp e with a'|a'
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a'
      exact List.mem_append_left _ (b w z ⟨v,u,y⟩)
    exact List.mem_append_right _ (g z v u (passes.mpr ⟨p,q,a',w,y⟩))

theorem negative (h : Limited A clock book m N) (d : N≤i)
    (a : batch A clock book D (book.length*m) z i=true) : ¬stops z := by
  classical
  intro e
  obtain ⟨xs,l,f⟩ := budget h d
  obtain ⟨j,k,b,_,y⟩ := duplicate (fun j => (pad z D j).2.x) l (fun r g =>
    f _ ((padded z D r).mpr e) ((checks.mp a) r g).1 ((checks.mp a) r g).2)
  rw [index,index] at y
  omega

theorem many (h : Correct A) (r : ∀z,live z → D≤z.2.x →
    ∃M,∀i,M≤i → R i → eligible A clock book i z=true)
    (v : live z) (L : Nat) : ∃M,∀i,M≤i → R i → batch A clock book D L z i=true := by
  have d (j : Nat) : live (pad z D j) := fun a => v ((padded z D j).mp a)
  have b (j : Nat) := r _ (d j) (by rw [index];omega)
  induction L with
  | zero =>
    obtain ⟨M,l⟩ := b 0
    refine ⟨M,fun i u t => checks.mpr (fun j g => ⟨silent h (d j) _,?_⟩)⟩
    rw [show j=0 by omega]
    exact l i u t
  | succ L ih =>
    obtain ⟨M,l⟩ := b (L+1)
    obtain ⟨U,a⟩ := ih
    refine ⟨M+U,fun i u t => checks.mpr (fun j g => ?_)⟩
    by_cases e : j=L+1
    · subst j;exact ⟨silent h (d _) _,l i (by omega) t⟩
    exact checks.mp (a i (by omega) t) j (by omega)

theorem decision (h : Correct A) (b : Often R) (c : Limited A clock book m N)
    (r : ∀z,live z → D≤z.2.x → ∃M,∀i,M≤i → R i → eligible A clock book i z=true) :
    Decides (decideAt A clock book D (book.length*m) N) := by
  intro p s
  constructor
  · by_cases g : stops (p,s)
    · obtain ⟨t,y⟩ := (h _).mpr g
      exact ⟨t,true,by rw [decideAt,if_pos y]⟩
    obtain ⟨M,w⟩ := many h r g (book.length*m)
    obtain ⟨i,l,u⟩ := b (N+M)
    exact ⟨i,false,by rw [decideAt,if_neg (fun e => g ((h _).mp ⟨i,e⟩)),
      if_pos ⟨by omega,w i (by omega) u⟩]⟩
  intro i y v
  rw [decideAt] at v
  split at v
  · rename_i e
    cases v
    exact ⟨fun _ => (h _).mp ⟨i,e⟩,fun _ => rfl⟩
  split at v
  · rename_i e
    cases v
    exact ⟨fun x => False.elim (by contradiction),fun z => False.elim (negative c e.1 e.2 z)⟩
  contradiction

theorem alternative {n : Nat} (h : Correct A) (v : Bound A clock n) :
    (∃(book : Book) (D L N : Nat),book.length≤n ∧ Decides (decideAt A clock book D L N)) ∨
    ∃a,Crowd A clock a := by
  classical
  by_cases u : ∃a,Crowd A clock a
  · exact .inr u
  obtain ⟨R,D,m,N,book,b,l,c,r⟩ := cover v h u
  exact .inl ⟨book,D,book.length*m,N,l,decision h b c r⟩

end Rule30.TrackQuorum.Checkpoint
