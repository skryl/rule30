import Rule30.CookQueue
import Rule30.Cascade

/-!
Finite control reading a moving orbit. Each transition may inspect the
whole moving row. It has no clock or absolute origin except through the
finite control. A transition to none emits an absorbing alarm.
-/

namespace Rule30.Cook.Monitor
open Ruler (frame)

abbrev Control (n : Nat) := Fin n → Row → Option (Fin n)
abbrev Start (n : Nat) := Nat × Fin n

variable {n : Nat} (δ : Control n) (x : Row)

def scan (q : Fin n) : Nat → Option (Fin n)
  | 0 => some q
  | k+1 => (scan q k).bind fun s => δ s (frame x k)

def fires (q : Fin n) := ∃ k, scan δ x q k=none

/-- The state just before observation at master age t. Only used at
or after the starting age. -/
def state (a : Start n) (t : Nat) := scan δ (frame x a.1) a.2 (t-a.1)
def quiet (a : Start n) := ¬ fires δ (frame x a.1) a.2
def meet (a b : Start n) :=
  ∃ t, a.1≤t ∧ b.1≤t ∧ state δ x a t=state δ x b t

theorem next {a : Start n} {t : Nat} (ht : a.1≤t) :
    state δ x a (t+1)=(state δ x a t).bind fun s => δ s (frame x t) := by
  unfold state
  rw [show t+1-a.1=t-a.1+1 by omega,scan,←Ruler.add,Nat.add_sub_of_le ht]

theorem same {a b : Start n} {t : Nat} (ha : a.1≤t) (hb : b.1≤t)
    (e : state δ x a t=state δ x b t) (k : Nat) :
    state δ x a (t+k)=state δ x b (t+k) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [←Nat.add_assoc,next δ x (show a.1≤t+k by omega),
      next δ x (show b.1≤t+k by omega),ih]

theorem absorbed {a : Start n} {t : Nat} (ht : a.1≤t)
    (e : state δ x a t=none) (k : Nat) : state δ x a (t+k)=none := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [←Nat.add_assoc,next δ x (show a.1≤t+k by omega),ih]
    rfl

theorem alarm (a : Start n) :
    fires δ (frame x a.1) a.2 ↔ ∃ t, a.1≤t ∧ state δ x a t=none := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨a.1+k,by omega,by rwa [state,Nat.add_sub_cancel_left]⟩
  · rintro ⟨t,_,h⟩
    exact ⟨t-a.1,h⟩

theorem live {a : Start n} (h : quiet δ x a) (t : Nat) :
    state δ x a t≠none := fun e => h ⟨_,e⟩

theorem silent {a b : Start n} (m : meet δ x a b) (h : quiet δ x b) :
    quiet δ x a := by
  intro f
  obtain ⟨u,hu,r⟩ := (alarm δ x a).mp f
  obtain ⟨t,p,q,e⟩ := m
  apply live δ x h (t+u)
  rw [←same δ x p q e u,Nat.add_comm]
  exact absorbed δ x hu r t

theorem horizon (L : List (Start n)) : ∃ t, ∀ a ∈ L, a.1≤t := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨a.1+t,fun b m => ?_⟩
    rcases List.mem_cons.mp m with rfl|l
    · omega
    have := h b l
    omega

/-- At a common age, pairwise disjoint silent paths are all in
different live states. -/
theorem bound (L : List (Start n)) (h : ∀ a ∈ L, quiet δ x a)
    (p : L.Pairwise fun a b => ¬meet δ x a b) : L.length≤n := by
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨t,r⟩ := horizon L
  let a (i : Nat) : Start n := L[min i n]'(by omega)
  have m (i : Nat) : a i ∈ L := List.mem_of_getElem rfl
  have z (i : Nat) : ∃ q, state δ x (a i) t=some q :=
    Option.ne_none_iff_exists'.mp (live δ x (h _ (m i)) _)
  let q (i : Nat) := Classical.choose (z i)
  obtain ⟨i,j,u,v,e⟩ := Cascade.duplicate n (fun i => (q i).val) (fun i => (q i).isLt)
  have eq : state δ x (a i) t=state δ x (a j) t :=
    (Classical.choose_spec (z i)).trans
      ((congrArg some (Fin.ext e : q i=q j)).trans (Classical.choose_spec (z j)).symm)
  exact List.pairwise_iff_getElem.mp p (min i n) (min j n) (by omega) (by omega)
    (by omega) ⟨t,r _ (m i),r _ (m j),eq⟩

end Rule30.Cook.Monitor
