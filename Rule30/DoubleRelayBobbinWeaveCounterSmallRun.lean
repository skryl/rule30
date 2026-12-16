import Rule30.DoubleRelayBobbinWeaveCounterSmallCode

/-! The compressed controller applies the same action to every
reachable cell. Expansion commutes with each track step, including
prefix parity, broadcast and termination. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter.Small
set_option Elab.async false
variable {Q : Type}

def machine (p : Program Q) : Track.Controller (Letter Q) where
  kind v := kind p (expand v)
  flag v := flag p (expand v)
  output b v := (output p b (expand v)).map shrink

def input (s : Two.Config Q) := (compact s).map shrink

theorem smallInput (s : Two.Config Q) : (input s).length≤2*max 1 (max s.x s.y) := by
  rw [input,List.length_map]
  exact linear _

private theorem map_id {f : Cell Q → Cell Q} {w : List (Cell Q)}
    (h : ∀t∈w,f t=t) : w.map f=w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons,h _ List.mem_cons_self,ih (fun y a => h _ (List.mem_cons_of_mem _ a))]

theorem start (s : Two.Config Q) : (input s).map expand=compact s := by
  rw [input,List.map_map]
  apply map_id
  intro x a
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  exact expand_shrink _ (origin_ok _ _ _)

theorem visible (s : Two.Config Q) : read ((input s).map expand)=some s := by
  rw [start,read_compact]

theorem present (s : Two.Config Q) : input s≠[] := by
  intro h
  have v := start s
  rw [h,List.map_nil] at v
  exact Counter.present _ _ v.symm

theorem shape (p : Program Q) (w : List (Letter Q)) :
    Track.kind (machine p) w=Track.kind (controller p) (w.map expand) := by
  cases w <;> rfl

theorem marks (p : Program Q) (w : List (Letter Q)) :
    Track.count (machine p) w=Track.count (controller p) (w.map expand) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have a : (controller p).flag (expand x)=(machine p).flag x := rfl
    simp only [Track.count,List.map_cons,List.filter_cons,a] at ih ⊢
    split <;> simp [ih]

theorem ready (p : Program Q) (w : List (Letter Q))
    (h : Track.Ready (controller p) (w.map expand)) : Track.Ready (machine p) w := by
  rw [Track.Ready,shape,marks]
  exact ⟨by simpa using h.1,fun x a => h.2.1 _ (List.mem_map_of_mem a),h.2.2⟩

theorem lift (p : Program Q) (b : Bool) (x : Letter Q) :
    ((machine p).output b x).map expand=(controller p).output b (expand x) := by
  change ((output p b (expand x)).map shrink).map expand=_
  rw [List.map_map]
  exact map_id (fun t g => expand_shrink t (output_ok p _ _ b (legal x) g))

theorem localMap (p : Program Q) (b : Bool) (w : List (Letter Q)) :
    (w.flatMap ((machine p).output b)).map expand=
      (w.map expand).flatMap ((controller p).output b) := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.flatMap_cons,List.map_append,lift,ih,List.map_cons,List.flatMap_cons]

theorem sweep (p : Program Q) (b : Bool) (w : List (Letter Q)) :
    (Track.sweep (machine p) b w).map expand=
      Track.sweep (controller p) b (w.map expand) := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    simp only [Track.sweep,List.map_append,lift,ih,List.map_cons]
    rfl

theorem step (p : Program Q) (w : List (Letter Q)) :
    (Track.step (machine p) w).map expand=Track.step (controller p) (w.map expand) := by
  rw [Track.step,Track.step,shape]
  have h : (w.map expand).any (controller p).flag=w.any (machine p).flag := by
    rw [List.any_map];rfl
  cases Track.kind (controller p) (w.map expand) with
  | halt => rfl
  | «prefix» => exact sweep _ _ _
  | broadcast => rw [h];exact localMap _ _ _
  | localStep => exact localMap _ _ _

theorem iterate (p : Program Q) (w : List (Letter Q)) (t : Nat) :
    (iterateSource (Track.step (machine p)) w t).map expand=
      iterateSource (Track.step (controller p)) (w.map expand) t := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => rw [iterateSource,iterateSource,ih,step]

theorem simulate (p : Program Q) (s : Two.Config Q) (t : Nat) :
    (iterateSource (Track.step (machine p)) (input s) t).map expand=
      iterateSource (Track.step (controller p)) (compact s) t := by
  rw [iterate,start]

theorem correct (p : Program Q) (s : Two.Config Q) :
    Safe (machine p) (input s) ∧ (Halts (Track.step (machine p)) (·=[]) (input s) ↔
      Halts (Two.step p) (Two.stopped p) s) := by
  obtain ⟨a,h⟩ := compact_correct p s
  constructor
  · intro k
    dsimp only
    intro d
    apply ready
    rw [simulate]
    apply a
    rw [←simulate]
    simpa using d
  rw [←h]
  apply exists_congr
  intro j
  rw [←simulate]
  simp

theorem nonempty (p : Program Q) (x : Letter Q) (b : Bool)
    (h : (machine p).kind x≠.halt) : (machine p).output b x≠[] := by
  intro e
  have v := lift p b x
  rw [e,List.map_nil] at v
  exact Counter.nonempty p (expand x) b h v.symm

theorem two (p : Program Q) (x : Letter Q) (b : Bool) :
    ((machine p).output b x).length≤2 := by
  change ((output p b (expand x)).map shrink).length≤_
  rw [List.length_map,output]
  split <;> simp [double]
  split <;> simp [double]

end Rule30.DoubleRelay.Bobbin.Weave.Counter.Small
