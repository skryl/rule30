import Rule30.HiddenFollowPhaseCheck

/-!
Composing the six checked flights. At every crossing the western
remainder is the same installed program in its new clock phase.
The terminal edge stays on the idle clock throughout the journey.
-/
namespace Rule30.HiddenFollow.Phase
open HiddenTile
open Ruler (frame)

def distance : List Bool → Nat
  | [] => 0
  | b::v => span b+distance v

def finish (s : State) : List Bool → State
  | [] => s
  | b::v => finish (s.next b) v

def elapsed (s : State) : List Bool → Nat
  | [] => 0
  | b::v => s.cost b+elapsed (s.next b) v

variable {x : Row} {j : Int} {p q : Nat} {s : State} {bs tail : List Bool}

theorem Border.rephase (h : Border x j p) (e : p%34=q%34) : Border x j q := by
  rw [Border,pair] at h ⊢
  rwa [←e]

theorem Cold.bottom (h : Cold x j p (bs++tail)) (e : Border x j p) :
    Border x (j-↑(distance bs)) (p+13*bs.length) := by
  induction bs generalizing j p with
  | nil => simpa [distance] using e
  | cons b bs ih =>
    rw [List.cons_append,Cold] at h
    rw [distance,List.length_cons,show j-↑(span b+distance bs)=j-↑(span b)-↑(distance bs) by omega,
      show p+13*(bs.length+1)=p+13+13*bs.length by omega]
    exact ih h.2 (exposed h.1)

theorem travel (h : s.On x j) (r : Cold x j s.phase (bs++tail)) :
    (finish s bs).On (frame x (elapsed s bs)) (j-↑(distance bs)) ∧
    Cold (frame x (elapsed s bs)) (j-↑(distance bs)) (finish s bs).phase tail ∧
    ∀ t<elapsed s bs, Border (frame x t) (j-↑(distance bs)) (s.phase+13*bs.length+t) := by
  induction bs generalizing x j s with
  | nil =>
    rw [List.nil_append] at r
    simpa [finish,distance,elapsed,Ruler.origin] using And.intro h r
  | cons b bs ih =>
    rw [List.cons_append,Cold] at r
    obtain ⟨z,e⟩ := route h r.1 (verified s b)
    have g := s.cycle b
    have cold := (r.2.wait e).rephase g
    obtain ⟨y,u,v⟩ := ih z cold
    rw [finish,distance,elapsed,Ruler.add,List.length_cons,
      show j-↑(span b+distance bs)=j-↑(span b)-↑(distance bs) by omega]
    refine ⟨y,u,fun t l => ?_⟩
    by_cases m : t<s.cost b
    · have c := r.2.wait (t:=t) (fun k d => e k (by omega))
      exact (c.bottom (e t m)).rephase (by omega)
    have d := v (t-s.cost b) (by omega)
    rw [←Ruler.add,show s.cost b+(t-s.cost b)=t by omega] at d
    exact d.rephase (by omega)

theorem distance_append (u v : List Bool) : distance (u++v)=distance u+distance v := by
  induction u with
  | nil => simp [distance]
  | cons b u ih => simp [distance,ih,Nat.add_assoc]

theorem finish_append (s : State) (u v : List Bool) :
    finish s (u++v)=finish (finish s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => exact ih _

theorem elapsed_append (s : State) (u v : List Bool) :
    elapsed s (u++v)=elapsed s u+elapsed (finish s u) v := by
  induction u generalizing s with
  | nil => simp [elapsed,finish]
  | cons b u ih =>
    rw [List.cons_append,elapsed,elapsed,finish,ih,Nat.add_assoc]

end Rule30.HiddenFollow.Phase
