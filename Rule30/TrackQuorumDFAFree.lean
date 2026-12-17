import Rule30.TrackQuorumDFACycles

/-! The return words AB and BA have the same positive length and
opposite first bits. Their arbitrary concatenations stay live.
Thus a small unresolved language forces irreversible rejection on
all but at most one nonreporting input. -/
namespace Rule30.TrackQuorum.DFA.Predict
open TrackHeartbeat
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} {M : Reader α} {q r : α} {pool : List α} {n : Nat}
variable {x : Row} {i : Int} {f : Nat → Bool}

def write (a b : List Bool) : List Bool → List Bool
  | [] => []
  | false::v => (false::a) ++ write a b v
  | true::v => (true::b) ++ write a b v

theorem writeLength (a b : List Bool) (e : a.length=b.length) (v : List Bool) :
    (write a b v).length=(a.length+1)*v.length := by
  induction v with
  | nil => simp [write]
  | cons c v ih =>
    cases c <;> simp only [write,List.length_append,List.length_cons,Nat.mul_succ,ih,e] <;> omega

theorem writeInj (a b u v : List Bool) (e : write a b u=write a b v) : u=v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons c v => cases c <;> simp [write] at e
  | cons c u ih =>
    cases v with
    | nil => cases c <;> simp [write] at e
    | cons d v =>
      cases c <;> cases d <;> simp [write] at e ⊢ <;> exact ih _ e

theorem writeReturn {a b : List Bool} (d : Return M r (false::a))
    (e : Return M r (true::b)) (v : List Bool) : Return M r (write a b v) := by
  induction v with
  | nil => exact ⟨d.1.initial,rfl⟩
  | cons c v ih =>
    cases c
    · exact together d ih
    exact together e ih

/-- A waiting prefix followed by a fixed-rate injective binary code. -/
def Binary (M : Reader α) (q : α) (n : Nat) :=
  ∃(u : List Bool) (k : Nat) (encode : List Bool → List Bool),0<k ∧ k≤2*n ∧
    (∀a b,encode a=encode b → a=b) ∧
    (∀a,(encode a).length=k*a.length) ∧
    (∀a,Wait M q (u++encode a))

theorem binary (e : Fork M r n) {u : List Bool} (a : Wait M q u) (t : walk M q u=r) :
    Binary M q n := by
  obtain ⟨v,h,b⟩ := e false
  obtain ⟨w,l,c⟩ := e true
  let p := v++(true::w)
  let s := w++(false::v)
  have m : p.length=s.length := by simp [p,s];omega
  have d : Return M r (false::p) := together b c
  have g : Return M r (true::s) := together c b
  refine ⟨u,p.length+1,write p s,Nat.succ_pos _,?_,writeInj p s,writeLength p s m,?_⟩
  · simp only [p,List.length_append,List.length_cons];omega
  intro z
  exact joined a (by rw [t];exact (writeReturn d g z).1)

theorem abundant (cap : Covers M pool) (h : ¬Carries x i) (a : Open M q (sample x i)) :
    Binary M q pool.length := by
  have ordered : Ordered (fun j => 8^j) :=
    fun _ _ l => Nat.pow_le_pow_right (by decide) l
  have sparse : Sparse (fun j => 8^j) :=
    ⟨1,fun j => by rw [Nat.mul_one];exact Nat.pow_le_pow_right (by decide) (by omega)⟩
  obtain ⟨r,_,fork,g⟩ := branching cap h a ordered sparse 0
  obtain ⟨t,_,_,e,_⟩ := g false 0
  obtain ⟨u,b,c⟩ := segment a 0 t
  rw [Nat.zero_add,e] at c
  exact binary fork b c

def Dead (M : Reader α) (q : α) := ∀v,¬M.detects (walk M q v)

/-- An irreversible negative answer, with all earlier dates silent. -/
def Reject (M : Reader α) (q : α) (f : Nat → Bool) :=
  ∃t,(∀k,k≤t → ¬M.detects (state M q f k)) ∧ Dead M (state M q f t)

theorem rejected (e : Reject M q f) : ¬Accept M q f := by
  obtain ⟨t,l,h⟩ := e
  rintro ⟨u,d⟩
  by_cases a : u≤t
  · exact l u a d
  obtain ⟨v,g⟩ := suffix M q f t (u-t)
  rw [show t+(u-t)=u by omega] at g
  exact h v (by rw [g];exact d)

theorem unresolved (a : ¬Accept M q f) (b : ¬Reject M q f) : Open M q f := by
  classical
  intro t
  refine ⟨fun e => a ⟨t,e⟩,?_⟩
  apply Classical.byContradiction
  intro h
  exact b ⟨t,fun k _ e => a ⟨k,e⟩,fun v e => h ⟨v,e⟩⟩

theorem exceptional (cap : Covers M pool) (thin : ¬Binary M q pool.length)
    (p : CTS.Program) (u v : Word) (i : Int)
    (a : Open M q (sample ((Queue.code p).row u) i))
    (b : Open M q (sample ((Queue.code p).row v) i)) : u=v := by
  classical
  apply unique p u v i
  · exact Classical.byContradiction fun e => thin (abundant cap e a)
  exact Classical.byContradiction fun e => thin (abundant cap e b)

/-- Outside at most one finite input word, the machine must eventually
report or enter a state from which no possible continuation can report. -/
theorem dichotomy (cap : Covers M pool) (thin : ¬Binary M q pool.length)
    (p : CTS.Program) (i : Int) :
    ∃v,∀u,u≠v → Accept M q (sample ((Queue.code p).row u) i) ∨
      Reject M q (sample ((Queue.code p).row u) i) := by
  classical
  have a : ∃v,∀u,Open M q (sample ((Queue.code p).row u) i) → u=v := by
    by_cases h : ∃v,Open M q (sample ((Queue.code p).row v) i)
    · obtain ⟨v,e⟩ := h
      exact ⟨v,fun u d => exceptional cap thin p u v i d e⟩
    exact ⟨[],fun u d => False.elim (h ⟨u,d⟩)⟩
  obtain ⟨v,d⟩ := a
  refine ⟨v,fun u c => ?_⟩
  by_cases h : Accept M q (sample ((Queue.code p).row u) i)
  · exact .inl h
  exact .inr (Classical.byContradiction fun e => c (d u (unresolved h e)))

end Rule30.TrackQuorum.DFA.Predict
