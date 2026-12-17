import Std

/-! A waiting state can still reach a report but does not report yet.
We only count such states, allowing arbitrary accepting and dead regions.
The cost of leaving a set of k current states is at most n + 1 − k,
where n bounds the number of waiting states in the whole machine. -/
namespace Rule30.TrackQuorum.DFA
set_option Elab.async false
set_option maxHeartbeats 1200000

structure Reader (α : Type) where
  step : α → Bool → α
  detects : α → Prop

variable {α : Type}

def walk (M : Reader α) (q : α) : List Bool → α
  | [] => q
  | b::v => walk M (M.step q b) v

def Live (M : Reader α) (q : α) :=
  ¬M.detects q ∧ ∃v,M.detects (walk M q v)

/-- The trajectory waits throughout the word, endpoints included. -/
def Wait (M : Reader α) (q : α) : List Bool → Prop
  | [] => Live M q
  | b::v => Live M q ∧ Wait M (M.step q b) v

def Covers (M : Reader α) (pool : List α) := ∀q,Live M q → q∈pool

variable {M : Reader α} {q : α} {v w : List Bool} {pool s : List α}

theorem walk_append (M : Reader α) (q : α) (v w : List Bool) :
    walk M q (v++w)=walk M (walk M q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons b v ih => exact ih (M.step q b)

theorem Wait.initial (h : Wait M q v) : Live M q := by
  cases v with
  | nil => exact h
  | cons b v => exact h.1

theorem Wait.after (h : Wait M q (v++w)) : Wait M (walk M q v) w := by
  induction v generalizing q with
  | nil => exact h
  | cons b v ih => exact ih (q:=M.step q b) h.2

theorem count (h : s.Nodup) (a : ∀x∈s,x∈pool) : s.length≤pool.length := by
  classical
  induction s generalizing pool with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    have m := a x List.mem_cons_self
    have b := ih (pool:=pool.erase x) h.2 fun y g =>
      (List.mem_erase_of_ne (fun e : y=x => h.1 (e ▸ g))).mpr (a y (List.mem_cons_of_mem _ g))
    rw [List.length_erase_of_mem m] at b
    have : 0<pool.length := List.length_pos_of_mem m
    rw [List.length_cons]
    omega

theorem thin (s : List α) : ∃u : List α,
    u.Nodup ∧ u.length≤s.length ∧ ∀q,q∈u ↔ q∈s := by
  classical
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨u,h,l,m⟩ := ih
    by_cases a : x∈u
    · refine ⟨u,h,by simp;omega,fun q => ⟨fun g => List.mem_cons_of_mem _ ((m q).mp g),?_⟩⟩
      intro g
      rcases List.mem_cons.mp g with rfl|b
      · exact a
      exact (m q).mpr b
    exact ⟨x::u,List.nodup_cons.mpr ⟨a,h⟩,by simp [l],fun q => by simp [m]⟩

theorem minimal {P : Nat → Prop} (h : ∃n,P n) : ∃n,P n ∧ ∀m,P m → n≤m := by
  classical
  obtain ⟨n,g⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃m,m<n ∧ P m
    · obtain ⟨m,l,v⟩ := a
      exact ih m l v
    exact ⟨n,g,fun m b => Nat.le_of_not_gt (fun l => a ⟨m,l,b⟩)⟩

/-- Follow a shortest escape from any state of s. Each live intermediate
state can be added to s, since an earlier visit would shorten the escape. -/
theorem distance (cap : Covers M pool) (h : s.Nodup) (all : ∀x∈s,Live M x)
    (a : q∈s) (exits : ¬Live M (walk M q w))
    (best : ∀x∈s,∀v,¬Live M (walk M x v) → w.length≤v.length) :
    w.length+s.length≤pool.length+1 := by
  classical
  induction w generalizing q s with
  | nil => exact absurd (all q a) exits
  | cons b w ih =>
    let r := M.step q b
    have short (v : List Bool) (z : ¬Live M (walk M r v)) : w.length≤v.length := by
      have d := best q a (b::v) z
      simpa using d
    have e : ¬Live M (walk M r w) := exits
    by_cases z : Live M r
    · have fresh : r∉s := by
        intro m
        have d := best r m w e
        rw [List.length_cons] at d
        omega
      have k : ∀x∈r::s,Live M x := by
        intro x j
        rcases List.mem_cons.mp j with rfl|m
        · exact z
        exact all x m
      have g := ih (s:=r::s) (q:=r) (List.nodup_cons.mpr ⟨fresh,h⟩) k
        List.mem_cons_self e fun x j v d => by
          rcases List.mem_cons.mp j with rfl|m
          · exact short v d
          have t := best x m v d
          rw [List.length_cons] at t
          omega
      rw [List.length_cons] at g ⊢
      omega
    have f := short [] z
    have g := count h (pool:=pool) (fun x m => cap x (all x m))
    rw [List.length_nil] at f
    rw [List.length_cons]
    omega

theorem escape (cap : Covers M pool) (h : s.Nodup) (all : ∀x∈s,Live M x)
    (l : 0<s.length) :
    ∃q∈s,∃w : List Bool,¬Live M (walk M q w) ∧ w.length+s.length≤pool.length+1 := by
  let P := fun n : Nat => ∃q∈s,∃w : List Bool,w.length=n ∧ ¬Live M (walk M q w)
  have a : ∃n,P n := by
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos l)
    obtain ⟨v,d⟩ := (all x List.mem_cons_self).2
    exact ⟨_,x,List.mem_cons_self,v,rfl,fun u => u.1 d⟩
  obtain ⟨n,⟨q,b,w,rfl,e⟩,g⟩ := minimal a
  exact ⟨q,b,w,e,distance cap h all b e (fun x j v d => g v.length ⟨x,j,v,rfl,d⟩)⟩

end Rule30.TrackQuorum.DFA
