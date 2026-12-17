import Rule30.TrackQuorumCheckpointRoster

/-! Choose a finite list of actual divergent starts which witness
many distinct counter values in a given state. On a subsequence of
the checkpoints one of two things happens. The list works, or that
state eventually misses every fixed divergent input of large X. -/
namespace Rule30.TrackQuorum.Checkpoint
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def Often (Q : Nat → Prop) := ∀N,∃i,N≤i ∧ Q i

def Heavy (P : Input → Prop) (B m : Nat) :=
  ∀xs : List Nat,(∀z,P z → B≤z.2.x → z.2.x∈xs) → m≤xs.length

variable {α : Type} (A : Trace α) (clock : Nat → Nat)

def Group (a : Input) (i : Nat) (P : Input → Prop) (z : Input) :=
  P z ∧ Clear A z (clock i) ∧ Same A clock z a i

def live (z : Input) := ¬stops z

def Crowd (a : Input) :=
  live a ∧ ∀m N,∃i,N≤i ∧ Heavy (Group A clock a i live) 0 m ∧
    Heavy (Group A clock a i stops) 0 m

abbrev Badge := Option (List Input)

variable {A clock} {B m n : Nat} {a z : Input} {P : Input → Prop}

theorem fewer (h : Heavy P B m) (l : n≤m) : Heavy P B n :=
  fun xs g => Nat.le_trans l (h xs g)

theorem extra (h : Heavy P (z.2.x+1) m) (d : P z) (l : B≤z.2.x) :
    Heavy P B (m+1) := by
  intro xs f
  have e := f z d l
  have b : m≤(xs.erase z.2.x).length := by
    apply h
    intro w g r
    exact (List.mem_erase_of_ne (by omega : w.2.x≠z.2.x)).mpr (f w g (by omega))
  rw [List.length_erase_of_mem e] at b
  have := List.length_pos_of_mem e
  omega

theorem silent (a : Correct A) (g : live z) (t : Nat) : Clear A z t :=
  fun j _ => Bool.eq_false_iff.mpr (fun e => g ((a z).mp ⟨j,e⟩))

variable [DecidableEq α]

def test (A : Trace α) (clock : Nat → Nat) (a : Input) (i : Nat) : Badge → Bool
  | none => false
  | some peers => peers.all fun z => decide (A.memory z (clock i)=A.memory a (clock i))

def plus (z : Input) : Badge → Badge
  | none => none
  | some b => some (z::b)

theorem appendTest (A : Trace α) (clock : Nat → Nat) (a z : Input) (i : Nat) (c : Badge) :
    test A clock a i (plus z c)=true ↔ Same A clock z a i ∧ test A clock a i c=true := by
  cases c <;> simp [plus,test,Same]

theorem peers (h : Correct A) (a : Input) (m B : Nat) (Q : Nat → Prop) (q : Often Q) :
    ∃(R : Nat → Prop) (D : Nat) (c : Badge),Often R ∧ (∀i,R i → Q i) ∧
      (∀i,test A clock a i c=true → Heavy (Group A clock a i live) B m) ∧
      (∀z,live z → D≤z.2.x → ∃N,∀i,N≤i → R i → Same A clock z a i → test A clock a i c=true) := by
  classical
  induction m generalizing B Q with
  | zero =>
    exact ⟨Q,0,some [],q,fun _ v => v,fun _ _ _ _ => Nat.zero_le _,
      fun _ _ _ => ⟨0,fun _ _ _ _ => rfl⟩⟩
  | succ m ih =>
    by_cases e : ∃z,live z ∧ B≤z.2.x ∧ Often (fun i => Q i ∧ Same A clock z a i)
    · obtain ⟨z,l,d,u⟩ := e
      obtain ⟨R,D,c,v,f,w,b⟩ := ih (z.2.x+1) _ u
      refine ⟨R,D,plus z c,v,fun i g => (f i g).1,fun i y => ?_,fun j g s => ?_⟩
      · obtain ⟨x,k⟩ := (appendTest ..).mp y
        exact extra (w i k) ⟨l,silent h l _,x⟩ d
      obtain ⟨N,p⟩ := b j g s
      exact ⟨N,fun i t k r => (appendTest ..).mpr ⟨(f i k).2,p i t k r⟩⟩
    refine ⟨Q,B,none,q,fun _ v => v,fun _ x => False.elim (by contradiction),fun z l d => ?_⟩
    have y : ¬Often (fun i => Q i ∧ Same A clock z a i) := fun g => e ⟨_,l,d,g⟩
    obtain ⟨N,u⟩ := Classical.not_forall.mp y
    exact ⟨N,fun i v f b => False.elim (u ⟨i,v,f,b⟩)⟩

end Rule30.TrackQuorum.Checkpoint
