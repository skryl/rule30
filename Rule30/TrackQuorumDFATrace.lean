import Rule30.TrackQuorumDFAPredict
import Rule30.TrackPairReadAlgebra

/-! On all except at most one Queue input, *every* finite-state reader
at the given site visits a state with both next samples recurring away
from a sparse clock. Readers and clocks may vary between inputs. -/
namespace Rule30.TrackQuorum.DFA.Predict
open TrackHeartbeat
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {α : Type} {M : Reader α} {q : α} {pool : List α}
variable {x : Row} {i : Int} {clock : Nat → Nat}

def sample (x : Row) (i : Int) (t : Nat) := run x t i

def Recurs (M : Reader α) (q : α) (f : Nat → Bool) (clock : Nat → Nat)
    (W : Nat) (r : α) (b : Bool) :=
  ∀T,∃t,T≤t ∧ ¬Near clock t W ∧ state M q f t=r ∧ f t=b

theorem combine (pool : List α) (P : α → Nat → Prop)
    (a : ∀r∈pool,∃T,∀t,T≤t → P r t) :
    ∃T,∀r∈pool,∀t,T≤t → P r t := by
  induction pool with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨U,h⟩ := a x List.mem_cons_self
    obtain ⟨V,g⟩ := ih (fun y b => a y (List.mem_cons_of_mem _ b))
    refine ⟨U+V,fun r m t l => ?_⟩
    rcases List.mem_cons.mp m with rfl|c
    · exact h t (by omega)
    exact g r c t (by omega)

theorem both (h : ¬Carries x i) (a : Bounded M q (sample x i) pool)
    (m : Ordered clock) (s : Sparse clock) (W : Nat) :
    ∃r∈pool,∀b,Recurs M q (sample x i) clock W r b := by
  classical
  apply Classical.byContradiction
  intro bad
  let f := sample x i
  let g := fun r => decide (Recurs M q f clock W r true)
  let P := fun (r : α) (t : Nat) => ¬Near clock t W → state M q f t=r → g r=f t
  have one (r : α) (z : r∈pool) : ∃T,∀t,T≤t → P r t := by
    have none : ¬Recurs M q f clock W r (!g r) := by
      intro e
      have all : ∀b,Recurs M q f clock W r b := by
        by_cases k : Recurs M q f clock W r true
        · rw [show g r=true from decide_eq_true k,Bool.not_true] at e
          intro b
          cases b <;> assumption
        rw [show g r=false from decide_eq_false k,Bool.not_false] at e
        exact False.elim (k e)
      exact bad ⟨r,z,all⟩
    apply Classical.byContradiction
    intro b
    apply none
    intro T
    apply Classical.byContradiction
    intro y
    apply b
    refine ⟨T,fun t l v u => ?_⟩
    have w : f t≠(!g r) := fun d => y ⟨t,l,v,u,d⟩
    cases z₁ : f t <;> cases z₂ : g r <;> simp [z₁,z₂] at w ⊢
  obtain ⟨T,y⟩ := combine pool P one
  obtain ⟨t,d,v,u⟩ := errors h a g m s W T
  exact u (y _ (a t) t d v rfl)

theorem unique (p : CTS.Program) (u v : Word) (i : Int)
    (a : Carries ((Queue.code p).row u) i) (b : Carries ((Queue.code p).row v) i) : u=v := by
  rw [Queue.encoded,Queue.prepared] at a b
  have h := aligned (Queue.panel p).e.start a b
  rw [Queue.stamp,Queue.stamp] at h
  have e : (Queue.panel p).P*Queue.launch 0 u=(Queue.panel p).P*Queue.launch 0 v := by omega
  have k := Nat.eq_of_mul_eq_mul_left (show 0<(Queue.panel p).P from (Queue.panel p).e.positive _) e
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at k
  exact TrackPairRead.digit u v (by omega)

theorem split (p : CTS.Program) (u v : Word) (i : Int) (e : u≠v) :
    ¬Carries ((Queue.code p).row u) i ∨ ¬Carries ((Queue.code p).row v) i := by
  classical
  by_cases a : Carries ((Queue.code p).row u) i
  · exact .inr fun b => e (unique p u v i a b)
  exact .inl a

theorem controls (L : Family) (d : L.HasEdge) (i : Int) (n : Nat) :
    ∃m,n≤m ∧ ¬Carries (L.row Copper.GuardForever.away (Copper.GuardForever.start m)) i := by
  obtain ⟨m,b,_,e⟩ := d.live i n
  exact ⟨m,b,e⟩

end Rule30.TrackQuorum.DFA.Predict
