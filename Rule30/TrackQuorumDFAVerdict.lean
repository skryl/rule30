import Rule30.TrackQuorumDFAFree

/-! With n waiting states, permanent rejection is testable by examining
continuations of length at most n. The probe uses a supplied Boolean
test for the reader's reporting states. -/
namespace Rule30.TrackQuorum.DFA.Predict
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type}

def possible (M : Reader α) (mark : α → Bool) : Nat → α → Bool
  | 0,q => mark q
  | k+1,q => mark q || possible M mark k (M.step q false) || possible M mark k (M.step q true)

def seenBy (M : Reader α) (mark : α → Bool) (q : α) (f : Nat → Bool) (t : Nat) :=
  (List.range (t+1)).any (fun k => mark (state M q f k))

def inspect (M : Reader α) (mark : α → Bool) (n : Nat) (q : α) (f : Nat → Bool) (t : Nat) :=
  if seenBy M mark q f t then some true
  else if possible M mark n (state M q f t) then none
  else some false

def Faithful (M : Reader α) (mark : α → Bool) := ∀x,mark x=true ↔ M.detects x

variable {M : Reader α} {q : α} {pool : List α} {w : List Bool} {n t : Nat}
variable {f : Nat → Bool} {mark : α → Bool} {b : Bool}

theorem before (u : ¬M.detects q) (a : M.detects (walk M q w)) :
    ∃v b,Wait M q v ∧ M.detects (M.step (walk M q v) b) := by
  induction w generalizing q with
  | nil => exact False.elim (u a)
  | cons b w ih =>
    have h : Live M q := ⟨u,_,a⟩
    by_cases d : M.detects (M.step q b)
    · exact ⟨[],b,h,d⟩
    obtain ⟨v,c,e,t⟩ := ih d a
    exact ⟨b::v,c,by rw [Wait];exact ⟨h,e⟩,t⟩

theorem shortHit (cap : Covers M pool) (a : M.detects (walk M q w)) :
    ∃u : List Bool,u.length≤pool.length ∧ M.detects (walk M q u) := by
  by_cases k : M.detects q
  · exact ⟨[],Nat.zero_le _,k⟩
  obtain ⟨v,b,d,e⟩ := before k a
  obtain ⟨u,l,_,g⟩ := shortest cap d (rfl : walk M q v=walk M q v)
  exact ⟨u++[b],by simpa using l,by rw [walk_append,g];exact e⟩

theorem available (u : Faithful M mark) (a : M.detects (walk M q w)) (h : w.length≤n) :
    possible M mark n q=true := by
  induction n generalizing q w with
  | zero =>
    have b := List.eq_nil_of_length_eq_zero (by omega : w.length=0)
    subst w
    exact (u q).mpr a
  | succ n ih =>
    rw [possible,Bool.or_eq_true,Bool.or_eq_true]
    cases w with
    | nil => exact .inl (.inl ((u q).mpr a))
    | cons b w =>
      have d := ih (q:=M.step q b) (w:=w) a (by simpa using h)
      cases b
      · exact .inl (.inr d)
      exact .inr d

theorem deadEnd (u : Faithful M mark) (d : Dead M q) : possible M mark n q=false := by
  induction n generalizing q with
  | zero => exact Bool.eq_false_iff.mpr (fun e => d [] ((u q).mp e))
  | succ n ih =>
    have z : mark q=false := Bool.eq_false_iff.mpr (fun e => d [] ((u q).mp e))
    have w (b : Bool) : Dead M (M.step q b) := fun v => d (b::v)
    rw [possible,z,ih (w false),ih (w true)]
    rfl

theorem negative (cap : Covers M pool) (u : Faithful M mark) :
    possible M mark pool.length q=false ↔ Dead M q := by
  refine ⟨fun d v e => ?_,deadEnd u⟩
  obtain ⟨w,l,m⟩ := shortHit (q:=q) (w:=v) cap e
  have h := available u m l
  rw [d] at h
  contradiction

theorem earlier (u : Faithful M mark) :
    seenBy M mark q f t=true ↔ ∃k,k≤t ∧ M.detects (state M q f k) := by
  simp [seenBy,List.any_eq_true,show ∀x,mark x=true ↔ M.detects x from u,Nat.lt_succ_iff]

theorem sound (cap : Covers M pool) (u : Faithful M mark)
    (d : inspect M mark pool.length q f t=some b) : b=true ↔ Accept M q f := by
  unfold inspect at d
  split at d
  · rename_i h
    obtain ⟨k,_,g⟩ := (earlier u).mp h
    exact iff_of_true (Option.some.inj d).symm ⟨k,g⟩
  rename_i h
  split at d
  · contradiction
  rename_i p
  have r : Reject M q f := ⟨t,fun k l a => h ((earlier u).mpr ⟨k,l,a⟩),
    (negative cap u).mp (Bool.eq_false_iff.mpr p)⟩
  exact iff_of_false (by cases d;decide) (rejected r)

theorem complete (u : Faithful M mark) (n : Nat) (a : Accept M q f ∨ Reject M q f) :
    ∃t b,inspect M mark n q f t=some b := by
  rcases a with ⟨t,e⟩|⟨t,l,d⟩
  · exact ⟨t,true,if_pos ((earlier u).mpr ⟨t,Nat.le_refl _,e⟩)⟩
  have y : ¬seenBy M mark q f t=true := by
    intro h
    obtain ⟨k,h,b⟩ := (earlier u).mp h
    exact l k h b
  exact ⟨t,false,by rw [inspect,if_neg y,deadEnd u d];rfl⟩

end Rule30.TrackQuorum.DFA.Predict
