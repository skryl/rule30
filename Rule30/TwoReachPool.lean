import Rule30.TwoReachPoolFilter

/-!
Generate only consistent prefixes. Each round extends the preceding
survivors by one edge, then rejects incompatible row or guard constraints.
No full tables, input pairs, simulated trajectories or halt tests enter
the generator.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Path Edge history)
open Ray (Label State Table)
variable {m h : Nat} {q : Label m} {w : Path m}

def extend (ws : List (Path m)) :=
  cross ws (Paths.edges m) fun u e => u++[e]

def pool (q : Label m) : Nat → List (Path m)
  | 0 => [[]]
  | k+1 => (extend (pool q k)).filter (feasible q)

theorem edges_all (e : Edge m) : e ∈ Paths.edges m := by
  rcases e with ⟨d,q⟩
  exact List.mem_flatMap.mpr ⟨d,by cases d <;> decide,
    List.mem_map.mpr ⟨q,label_mem q,rfl⟩⟩

theorem edges_length (m : Nat) : (Paths.edges m).length=7*(m+1) := by
  change (cross Paths.moves (Paths.labels m) Prod.mk).length=_
  rw [cross_len,Paths.labels,List.length_ofFn]
  rfl

private theorem edges_distinct (m : Nat) : (Paths.edges m).Nodup := by
  have l : (Paths.labels m).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj v
    simp only [Paths.labels,List.getElem_ofFn]
    intro e
    exact Nat.ne_of_lt v (congrArg Fin.val e)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro d _
    exact List.Pairwise.map _ (fun i j g e => g (congrArg Prod.snd e)) l
  apply List.Pairwise.imp _ (by decide : Paths.moves.Nodup)
  intro i j g a u b v e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
  exact g (congrArg Prod.fst e)

theorem member_history (p : Table m) (s : State m) (h : Nat) :
    history p s h ∈ pool s.pc h := by
  induction h with
  | zero => simp [pool,history]
  | succ h ih =>
    rw [pool,List.mem_filter]
    refine ⟨?_,keeps _ _ _⟩
    rw [history_append]
    exact cross_mem _ ih (edges_all _)

theorem sound (u : w ∈ pool q h) : w.length=h ∧ feasible q w=true := by
  induction h generalizing w with
  | zero =>
    rw [pool,List.mem_singleton] at u
    subst w
    exact ⟨rfl,(feasible_iff _ _).mpr ⟨fun _ => .halt,0,0,rfl⟩⟩
  | succ h ih =>
    rw [pool,List.mem_filter,extend,cross,List.mem_flatMap] at u
    obtain ⟨⟨a,e,g⟩,v⟩ := u
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp g
    exact ⟨by simp [(ih e).1],v⟩

theorem exact_pool : w ∈ pool q h ↔ w.length=h ∧ feasible q w=true := by
  refine ⟨sound,?_⟩
  rintro ⟨l,g⟩
  obtain ⟨p,x,y,v⟩ := (feasible_iff q w).mp g
  have e := (start_trace p ⟨q,x,y⟩ w).mp v
  rw [l] at e
  rw [e]
  exact member_history p ⟨q,x,y⟩ h

theorem distinct (q : Label m) (h : Nat) : (pool q h).Nodup := by
  induction h with
  | zero => simp [pool]
  | succ h ih =>
    apply List.Pairwise.filter
    apply List.pairwise_flatMap.mpr
    constructor
    · intro u _
      apply List.Pairwise.map _ _ (edges_distinct m)
      intro a b g e
      exact g (List.cons.inj (List.append_inj_right e rfl)).1
    apply List.Pairwise.imp _ ih
    intro i j g a u b v e
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp v
    apply g
    have l := congrArg List.length e
    exact List.append_inj_left e (by simpa using l)

theorem exists_path (p : Table m) (s : State m) (h : Nat) :
    (pool s.pc h).any (Paths.valid p s)=true ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  rw [List.any_eq_true,← Paths.by_horizon]
  constructor
  · rintro ⟨u,e,v⟩
    exact ((Paths.accepts p s ((Paths.member h _).mpr (sound e).1)).mp v).2
  intro v
  exact ⟨_,member_history p s h,(Paths.accepts p s
    ((Paths.member h _).mpr (Paths.history_length p s h))).mpr ⟨rfl,v⟩⟩

end Rule30.Two.Reach.Pool
