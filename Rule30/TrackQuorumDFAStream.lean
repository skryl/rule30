import Rule30.TrackQuorumDFABound

/-! Any raw prefix containing a danger word settles eventual detection.
The same word works for all starting states and start dates. -/
namespace Rule30.TrackQuorum.DFA
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {α : Type}

def state (M : Reader α) (q : α) (f : Nat → Bool) : Nat → α
  | 0 => q
  | t+1 => M.step (state M q f t) (f t)

def Accept (M : Reader α) (q : α) (f : Nat → Bool) := ∃t,M.detects (state M q f t)

def Agree (T : Nat) (f g : Nat → Bool) := ∀t,t<T → f t=g t

def Seen (T : Nat) (f : Nat → Bool) (w : List Bool) :=
  ∃t,t+w.length≤T ∧ ∀i (h : i<w.length),f (t+i)=w[i]

variable {M : Reader α} {pool : List α} {q : α} {n T : Nat}
variable {f g : Nat → Bool} {w : List Bool}

theorem Agree.state_eq (a : Agree T f g) (M : Reader α) (q : α) (t : Nat) (l : t≤T) :
    state M q f t=state M q g t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state,state,ih (by omega),a t l]

theorem suffix (M : Reader α) (q : α) (f : Nat → Bool) (t k : Nat) :
    ∃v,walk M (state M q f t) v=state M q f (t+k) := by
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨v,a⟩ := ih
    exact ⟨v++[f (t+k)],by rw [walk_append,a];rfl⟩

theorem waitingUntil (a : Agree T f g) (hit : Accept M q f) (miss : ¬Accept M q g) :
    ∀t,t≤T → Live M (state M q f t) := by
  have quiet (u : Nat) (l : u≤T) : ¬M.detects (state M q f u) := by
    rw [a.state_eq M q u l]
    exact fun e => miss ⟨u,e⟩
  obtain ⟨u,e⟩ := hit
  have h : ¬u≤T := fun l => quiet u l e
  intro t b
  obtain ⟨v,r⟩ := suffix M q f t (u-t)
  rw [show t+(u-t)=u by omega] at r
  exact ⟨quiet t b,v,by rw [r];exact e⟩

theorem block (a : ∀t,t≤T → Live M (state M q f t)) (t : Nat) (l : t+w.length≤T)
    (b : ∀i (h : i<w.length),f (t+i)=w[i]) : Wait M (state M q f t) w := by
  induction w generalizing t with
  | nil => exact a t l
  | cons x w ih =>
    rw [List.length_cons] at l
    have c : f t=x := b 0 (by simp)
    rw [Wait,←c]
    refine ⟨a _ (by omega),ih (t+1) (by omega) ?_⟩
    intro i h
    rw [show t+1+i=t+(i+1) by omega]
    exact b (i+1) (by simpa)

theorem settled (a : Agree T f g) (b : Seen T f w) (e : ∀x,¬Wait M x w) (q : α) :
    Accept M q f ↔ Accept M q g := by
  classical
  obtain ⟨t,l,d⟩ := b
  constructor
  · intro x
    exact Classical.byContradiction fun y => e _ (block (waitingUntil a x y) t l d)
  intro y
  have c : Agree T g f := fun i h => (a i h).symm
  exact Classical.byContradiction fun x =>
    e _ (block (waitingUntil c y x) t l (fun i h => (c _ (by omega)).trans (d i h)))

/-- A common prefix distinguishing any two eventual answers must omit
one short word determined by the machine alone. -/
theorem omitted (cap : Covers M pool) (bound : pool.length≤n) :
    ∃w : List Bool,w.length≤budget n n ∧
      ∀q f g T,Agree T f g → Accept M q f → ¬Accept M q g → ¬Seen T f w := by
  obtain ⟨w,l,e⟩ := danger cap bound
  exact ⟨w,l,fun q _ _ _ a x y b => y ((settled a b e q).mp x)⟩

theorem identical (cap : Covers M pool) (bound : pool.length≤n) (a : Agree T f g)
    (rich : ∀w : List Bool,w.length≤budget n n → Seen T f w) (q : α) :
    Accept M q f ↔ Accept M q g := by
  obtain ⟨w,l,e⟩ := danger cap bound
  exact settled a (rich w l) e q

end Rule30.TrackQuorum.DFA
