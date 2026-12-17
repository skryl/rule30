import Rule30.TrackQuorumDFATrace

/-! Return paths through a waiting state. A shortest waiting path
from the chosen successor back to the state is simple, giving
a cycle of length at most the number of waiting states. -/
namespace Rule30.TrackQuorum.DFA.Predict
open TrackHeartbeat
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} {M : Reader α} {q r : α} {pool s : List α}
variable {w v : List Bool} {x : Row} {i : Int} {clock : Nat → Nat}
variable {f : Nat → Bool} {W : Nat} {b : Bool}

def Open (M : Reader α) (q : α) (f : Nat → Bool) := ∀t,Live M (state M q f t)

def Return (M : Reader α) (q : α) (w : List Bool) := Wait M q w ∧ walk M q w=q

def Fork (M : Reader α) (q : α) (n : Nat) :=
  ∀b,∃w : List Bool,w.length+1≤n ∧ Return M q (b::w)

theorem joined (a : Wait M q v) (h : Wait M (walk M q v) w) : Wait M q (v++w) := by
  induction v generalizing q with
  | nil => exact h
  | cons b v ih =>
    rw [List.cons_append,Wait]
    exact ⟨a.initial,ih (q:=M.step q b) a.2 h⟩

theorem together (a : Return M q v) (h : Return M q w) : Return M q (v++w) :=
  ⟨joined a.1 (by rw [a.2];exact h.1),by rw [walk_append,a.2,h.2]⟩

theorem simplePath (cap : Covers M pool) (h : s.Nodup) (all : ∀y∈s,Live M y)
    (a : q∈s) (safe : Wait M q w) (ends : walk M q w=r)
    (best : ∀y∈s,∀v,Wait M y v → walk M y v=r → w.length≤v.length) :
    w.length+s.length≤pool.length := by
  induction w generalizing q s with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact DFA.count h (fun y u => cap _ (all y u))
  | cons b w ih =>
    let z := M.step q b
    have t : Wait M z w := safe.2
    have e : walk M z w=r := ends
    have fresh : z∉s := fun m => by
      have d := best z m w t e
      rw [List.length_cons] at d
      omega
    have k : ∀y∈z::s,Live M y := by
      intro y j
      rcases List.mem_cons.mp j with rfl|m
      · exact t.initial
      exact all y m
    have g := ih (q:=z) (s:=z::s) (List.nodup_cons.mpr ⟨fresh,h⟩) k
      List.mem_cons_self t e fun y j v u d => by
        rcases List.mem_cons.mp j with rfl|m
        · have p : Wait M q (b::v) := by rw [Wait];exact ⟨safe.initial,u⟩
          exact Nat.le_of_succ_le_succ (best q a _ p d)
        have h := best y m v u d
        rw [List.length_cons] at h
        omega
    rw [List.length_cons] at g ⊢
    omega

theorem shortest (cap : Covers M pool) (s : Wait M q v) (e : walk M q v=r) :
    ∃u : List Bool,u.length+1≤pool.length ∧ Wait M q u ∧ walk M q u=r := by
  let P := fun n => ∃w : List Bool,w.length=n ∧ Wait M q w ∧ walk M q w=r
  obtain ⟨n,⟨u,rfl,a,h⟩,b⟩ := minimal (P:=P) ⟨_,v,rfl,s,e⟩
  refine ⟨u,?_,a,h⟩
  apply simplePath (s:=[q]) cap (by simp) _ List.mem_cons_self a h
  · intro y l w d g
    obtain rfl := List.mem_singleton.mp l
    exact b _ ⟨w,rfl,d,g⟩
  intro y l
  obtain rfl := List.mem_singleton.mp l
  exact a.initial

theorem segment (h : Open M q f) (t k : Nat) :
    ∃w,Wait M (state M q f t) w ∧ walk M (state M q f t) w=state M q f (t+k) := by
  induction k with
  | zero => exact ⟨[],h _,rfl⟩
  | succ k ih =>
    obtain ⟨v,s,d⟩ := ih
    refine ⟨v++[f (t+k)],joined s ?_,by rw [walk_append,d];rfl⟩
    rw [d,Wait,Wait]
    exact ⟨h _,h (t+k+1)⟩

theorem repeatEdge (cap : Covers M pool) (h : Open M q f)
    (e : Recurs M q f clock W r b) :
    ∃w : List Bool,w.length+1≤pool.length ∧ Return M r (b::w) := by
  obtain ⟨u,_,_,a,d⟩ := e 0
  obtain ⟨v,l,_,g,_⟩ := e (u+1)
  obtain ⟨w,t,y⟩ := segment h (u+1) (v-(u+1))
  rw [Nat.add_sub_of_le l,g,state,a,d] at y
  rw [state,a,d] at t
  obtain ⟨z,c,m,j⟩ := shortest cap t y
  refine ⟨z,c,?_,j⟩
  rw [Wait]
  exact ⟨by rw [←a];exact h u,m⟩

theorem branching (cap : Covers M pool) (h : ¬Carries x i)
    (a : Open M q (sample x i)) (m : Ordered clock) (s : Sparse clock) (W : Nat) :
    ∃r∈pool,Fork M r pool.length ∧ ∀b,Recurs M q (sample x i) clock W r b := by
  obtain ⟨r,l,c⟩ := both h (M:=M) (q:=q) (pool:=pool) (fun t => cap _ (a t)) m s W
  exact ⟨r,l,fun b => repeatEdge cap a (c b),c⟩

end Rule30.TrackQuorum.DFA.Predict
