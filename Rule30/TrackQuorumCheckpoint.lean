import Rule30.TrackQuorumDFADecision

/-! A bounded number of reachable memory values at monitored dates
gives a finite family of representative divergent runs. Every other
divergent run shares a state with one of them arbitrarily late. The
memory values may change with date and need no common finite pool. -/
namespace Rule30.TrackQuorum.Checkpoint
open Two.CM (Table State Terminates)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Input := Table × State
def stops (a : Input) := Terminates a.1 a.2

structure Trace (α : Type) where
  memory : Input → Nat → α
  report : Input → Nat → Bool

variable {α : Type} (A : Trace α) (clock : Nat → Nat)

def Correct := ∀a,(∃t,A.report a t=true) ↔ stops a
def Clear (a : Input) (t : Nat) := ∀j,j<t → A.report a j=false
def Same (a b : Input) (i : Nat) := A.memory a (clock i)=A.memory b (clock i)
def Bound (n : Nat) := ∀i,∃pool : List α,pool.length≤n ∧
  ∀a,¬stops a → A.memory a (clock i)∈pool

def Split (k : Nat) (family : Nat → Input) (cut : Nat) :=
  (∀i,i<k → ¬stops (family i)) ∧
  ∀i j,i<j → j<k → ∀u,cut≤u → ¬Same A clock (family i) (family j) u

def Meets (book : List Input) :=
  (∀a,a∈book → ¬stops a) ∧ ∀b,¬stops b →
    ∀N,∃i a,N≤i ∧ a∈book ∧ Same A clock b a i

variable {A clock} {n k cut : Nat} {family : Nat → Input}

theorem capacity (h : Bound A clock n) (r : Split A clock k family cut) : k≤n := by
  classical
  by_cases l : k≤n
  · exact l
  obtain ⟨pool,b,x⟩ := h cut
  obtain ⟨i,j,c,d,e⟩ := DFA.Predict.duplicate
    (fun i => A.memory (family i) (clock cut)) b (fun i p => x _ (r.1 i (by omega)))
  exact False.elim (r.2 i j c (by omega) cut (Nat.le_refl _) e)

theorem extend (r : Split A clock k family cut)
    (miss : ¬Meets A clock ((List.range k).map family)) :
    ∃g m,Split A clock (k+1) g m := by
  classical
  have only (a : Input) (e : a∈(List.range k).map family) : ¬stops a := by
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp e
    exact r.1 _ (List.mem_range.mp h)
  have x : ¬∀b,¬stops b → ∀N,∃i a,N≤i ∧ a∈(List.range k).map family ∧
      Same A clock b a i := fun z => miss ⟨only,z⟩
  obtain ⟨b,f⟩ := Classical.not_forall.mp x
  obtain ⟨d,u⟩ := Classical.not_imp.mp f
  obtain ⟨N,v⟩ := Classical.not_forall.mp u
  let g := fun i => if i=k then b else family i
  refine ⟨g,cut+N,fun i l => ?_,fun i j a c t y => ?_⟩
  · unfold g;split
    · exact d
    exact r.1 _ (by omega)
  unfold g
  rw [if_neg (by omega : i≠k)]
  by_cases e : j=k
  · rw [if_pos e]
    intro s
    exact v ⟨t,family i,by omega,
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,Eq.symm s⟩
  rw [if_neg e]
  exact r.2 i j a (by omega) t (by omega)

theorem representatives (h : Bound A clock n) :
    ∃book,book.length≤n ∧ Meets A clock book := by
  classical
  apply Classical.byContradiction
  intro b
  have many (k : Nat) : ∃g m,Split A clock k g m := by
    induction k with
    | zero => exact ⟨fun _ => ([],⟨0,0,0⟩),0,fun _ l => False.elim (by omega),
        fun _ _ _ l => False.elim (by omega)⟩
    | succ k ih =>
      obtain ⟨g,m,r⟩ := ih
      exact extend r (fun e => b ⟨_,by rw [List.length_map,List.length_range];exact capacity h r,e⟩)
  obtain ⟨_,_,r⟩ := many (n+1)
  exact Nat.not_succ_le_self _ (capacity h r)

end Rule30.TrackQuorum.Checkpoint
