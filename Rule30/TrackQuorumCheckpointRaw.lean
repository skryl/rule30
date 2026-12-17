import Rule30.TrackQuorumCheckpointRace

/-! Actual raw probes on unmodified Rule 30 orbits. The absolute
clock and current memory may choose both coordinates of the next
read. A live branch changes the response to the current raw bit,
with opposite bits witnessed by two legal, previously silent runs. -/
namespace Rule30.TrackQuorum.Checkpoint
open DFA.Predict (Decides)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

abbrev Installation := Input → Row

structure Reader (α : Type) where
  initial : α
  time : Nat → α → Nat
  site : Nat → α → Int
  respond : Nat → α → Bool → Option α

variable {α : Type} (M : Reader α) (x : Installation)

def bit (z : Input) (t : Nat) (q : α) :=
  run (x z) (M.time t q) (M.site t q)

def applyBit (z : Input) (t : Nat) (q : α) :=
  M.respond t q (bit M x z t q)

def state (z : Input) : Nat → α
  | 0 => M.initial
  | t+1 => (applyBit M x z t (state z t)).getD (state z t)

def trace : Trace α where
  memory := state M x
  report z t := (applyBit M x z t (state M x z t)).isNone

def Branch (a b : Input) (t : Nat) :=
  let q := state M x a t
  q=state M x b t ∧ Clear (trace M x) b t ∧
  bit M x a t q≠bit M x b t q ∧
  M.respond t q false≠M.respond t q true

def Fresh (a : Input) :=
  live a ∧ ∀N,∃b t,stops b ∧ N≤b.2.x ∧ N≤t ∧ Branch M x a b t

def Late (clock : Nat → Nat) := ∀L,∃N,∀i,N≤i → L≤clock i

variable {M x} {a b : Input} {t : Nat} {clock : Nat → Nat}

theorem responsive (z : live a) (h : Correct (trace M x)) (w : stops b)
    (g : state M x a t=state M x b t) (e : Clear (trace M x) b t) :
    ∃j,t≤j ∧ Branch M x a b j := by
  classical
  apply Classical.byContradiction
  intro miss
  have chase (i : Nat) (l : t≤i) :
      state M x a i=state M x b i ∧ Clear (trace M x) b i := by
    induction l with
    | refl => exact ⟨g,e⟩
    | @step i l ih =>
      obtain ⟨q,r⟩ := ih
      have eq : applyBit M x a i (state M x a i)=applyBit M x b i (state M x b i) := by
        rw [←q,applyBit,applyBit]
        by_cases same : bit M x a i (state M x a i)=bit M x b i (state M x a i)
        · rw [same]
        have y : M.respond i (state M x a i) false=M.respond i (state M x a i) true :=
          Classical.byContradiction (fun d => miss ⟨i,l,q,r,same,d⟩)
        cases bit M x a i (state M x a i) <;> cases bit M x b i (state M x a i) <;>
          first | rfl | exact y | exact y.symm
      refine ⟨by rw [state,state,eq,q],fun j p => ?_⟩
      by_cases k : j=i
      · subst j
        have y : (trace M x).report a i=false :=
          silent h z (i+1) i (Nat.lt_succ_self _)
        change (applyBit M x a i (state M x a i)).isNone=false at y
        rw [eq] at y
        exact y
      exact r j (by omega)
  obtain ⟨u,v⟩ := (h _).mpr w
  have c := (chase (t+u+1) (by omega)).2 u (by omega)
  rw [v] at c
  contradiction

theorem alive {A : Trace α} (h : Crowd A clock a) (N m : Nat) :
    ∃i b,N≤i ∧ m≤b.2.x ∧ stops b ∧ Clear A b (clock i) ∧ Same A clock b a i := by
  obtain ⟨i,l,_,v⟩ := h.2 (m+1) N
  classical
  by_cases b : ∃z,m≤z.2.x ∧ Group A clock a i stops z
  · obtain ⟨z,f,b⟩ := b
    exact ⟨i,z,l,f,b⟩
  have y := v (List.range m) (fun z e _ => List.mem_range.mpr
    (Nat.lt_of_not_ge (fun d => b ⟨z,d,e⟩)))
  rw [List.length_range] at y
  omega

theorem needed (h : Correct (trace M x)) (d : Late clock)
    (s : Crowd (trace M x) clock a) : Fresh M x a := by
  refine ⟨s.1,fun L => ?_⟩
  obtain ⟨N,u⟩ := d L
  obtain ⟨i,b,v,w,o,c,y⟩ := alive s N L
  obtain ⟨j,r,t⟩ := responsive s.1 h o (Eq.symm y) c
  exact ⟨b,j,o,w,Nat.le_trans (u _ v) r,t⟩

variable [DecidableEq α]

def Decision (A : Trace α) (clock : Nat → Nat) (n : Nat) :=
  ∃(book : Book) (D L N : Nat),book.length≤n ∧ Decides (decideAt A clock book D L N)

theorem physical {n : Nat} (h : Correct (trace M x)) (d : Late clock)
    (w : Bound (trace M x) clock n) :
    Decision (trace M x) clock n ∨
      ∃a,Crowd (trace M x) clock a ∧ Fresh M x a := by
  rcases alternative h w with y|⟨a,f⟩
  · exact .inl y
  exact .inr ⟨a,f,needed h d f⟩

end Rule30.TrackQuorum.Checkpoint
