import Rule30.CookMonitor

/-!
A finite list of silent starts suffices to certify silence on every
other start of the same moving orbit. Existence is nonuniform. The
test using the finite list has a terminating search in both cases.
-/

namespace Rule30.Cook.Monitor
open Ruler (frame)

variable {n : Nat} (δ : Control n) (x : Row)

def covers (L : List (Start n)) :=
  ∀ a : Start n, quiet δ x a → ∃ b ∈ L, meet δ x a b

theorem extend (k : Nat) (L : List (Start n)) (size : n<L.length+k)
    (h : ∀ a ∈ L, quiet δ x a) (p : L.Pairwise fun a b => ¬meet δ x a b) :
    ∃ F : List (Start n), F.length≤n ∧ (∀ a ∈ F, quiet δ x a) ∧ covers δ x F := by
  induction k generalizing L with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge (bound δ x L h p) size)
  | succ k ih =>
    by_cases c : covers δ x L
    · exact ⟨L,bound δ x L h p,h,c⟩
    obtain ⟨a,m⟩ := Classical.not_forall.mp c
    have r : quiet δ x a := Classical.byContradiction fun z =>
      m (fun t => False.elim (z t))
    refine ih (a::L) (by rw [List.length_cons];omega) ?_ ?_
    · intro b t
      rcases List.mem_cons.mp t with rfl | l
      · exact r
      exact h b l
    · exact List.pairwise_cons.mpr ⟨fun b l e => m (fun _ => ⟨b,l,e⟩),p⟩

theorem small :
    ∃ F : List (Start n), F.length≤n ∧ (∀ a ∈ F, quiet δ x a) ∧ covers δ x F :=
  extend δ x (n+1) [] (by simp) (by simp) (by simp)

def matchAt (a b : Start n) (t : Nat) : Bool :=
  decide (b.1≤t ∧ state δ x a t=state δ x b t)

/-- Increase t from the starting age until a Boolean is returned. -/
def test (L : List (Start n)) (a : Start n) (t : Nat) : Option Bool :=
  if a.1≤t then
    if state δ x a t=none then some true
    else if L.any (fun b => matchAt δ x a b t) then some false
    else none
  else none

def decides (f : Nat → Option Bool) (P : Prop) :=
  (∃ t b, f t=some b) ∧ ∀ t b, f t=some b → (b=true ↔ P)

theorem valid (L : List (Start n)) (h : ∀ b ∈ L, quiet δ x b)
    (c : covers δ x L) (a : Start n) :
    decides (test δ x L a) (fires δ (frame x a.1) a.2) := by
  constructor
  · by_cases f : fires δ (frame x a.1) a.2
    · obtain ⟨t,u,r⟩ := (alarm δ x a).mp f
      exact ⟨t,true,by rw [test,if_pos u,if_pos r]⟩
    obtain ⟨b,m,t,u,v,e⟩ := c a f
    have r : L.any (fun b => matchAt δ x a b t)=true :=
      List.any_eq_true.mpr ⟨b,m,decide_eq_true ⟨v,e⟩⟩
    exact ⟨t,false,by rw [test,if_pos u,if_neg (live δ x f t),if_pos r]⟩
  · intro t d e
    unfold test at e
    split at e
    · next u =>
        split at e
        · next f =>
            cases e
            exact iff_of_true rfl ((alarm δ x a).mpr ⟨t,u,f⟩)
        · split at e
          · next g =>
              cases e
              obtain ⟨b,m,r⟩ := List.any_eq_true.mp g
              have z : b.1≤t ∧ state δ x a t=state δ x b t := of_decide_eq_true r
              exact iff_of_false (by decide) (silent δ x ⟨t,u,z⟩ (h b m))
          · contradiction
    · contradiction

theorem total : ∃ L : List (Start n), L.length≤n ∧
    ∀ a, decides (test δ x L a) (fires δ (frame x a.1) a.2) := by
  obtain ⟨L,l,h,c⟩ := small δ x
  exact ⟨L,l,valid δ x L h c⟩

end Rule30.Cook.Monitor
