import Rule30.CompassBellCrestGridSeriesFinal

/-!
One shared bound and a mask select the active left operands.
Each armed position i compares i to the bound. Unarmed positions
compare the always-false sentinel against the same bound.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

def top (h : Nat) := 2^h-1
def stage (h n i : Nat) (b : Bool) : Input where
  h := h
  m := if b then min i (top h) else top h
  n := min n (top h)
  left := by unfold top;have := Nat.two_pow_pos h;split <;> omega
  right := by unfold top;have := Nat.two_pow_pos h;omega

def series (h n : Nat) : Nat → Word → List Input
  | _,[] => [stage h n (top h) true]
  | i,b::u => stage h n i b::series h n (i+1) u

def lead : Word → Nat
  | [] => 0
  | true::_ => 0
  | false::u => lead u+1

theorem limited (w : Word) : lead w≤w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih => cases b <;> rw [lead,List.length_cons] <;> omega

theorem count (h n i : Nat) (w : Word) : (series h n i w).length=w.length+1 := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih => rw [series,List.length_cons,ih,List.length_cons]

theorem uniform (h n i : Nat) (w : Word) : Uniform (series h n i w) h := by
  induction w generalizing i with
  | nil =>
    intro a e
    simp only [series,List.mem_singleton] at e
    rw [e];rfl
  | cons b w ih =>
    intro a e
    rw [series,List.mem_cons] at e
    rcases e with rfl|e
    · rfl
    exact ih _ _ e

variable {h n i : Nat} {w : Word}

theorem enabled (l : i≤top h) (r : n≤top h) (b : Bool) :
    (stage h n i b).hit ↔ b=true ∧ i<n := by
  unfold Input.hit stage
  simp only [Nat.min_eq_left l,Nat.min_eq_left r]
  cases b <;> simp <;> omega

theorem triggered (l : i+w.length=top h) (r : n≤top h) (p : i+lead w<n) :
    Earliest (series h n i w) (lead w) := by
  induction w generalizing i with
  | nil => rw [lead] at p;rw [List.length_nil] at l;omega
  | cons b w ih =>
    rw [List.length_cons] at l
    rw [series]
    cases b
    · rw [lead] at p ⊢
      exact .later (by rw [enabled (by omega) r];simp) (ih (by omega) (by omega))
    rw [lead] at p ⊢
    exact .now ((enabled (by omega) r true).mpr ⟨rfl,by omega⟩)

theorem dormant (l : i+w.length=top h) (r : n≤top h) (p : n≤i+lead w) :
    Dark (series h n i w) := by
  induction w generalizing i with
  | nil =>
    intro a e
    simp only [series,List.mem_singleton] at e
    rw [e,enabled (Nat.le_refl _) r];omega
  | cons b w ih =>
    rw [List.length_cons] at l
    intro a e
    rw [series,List.mem_cons] at e
    rcases e with rfl|e
    · rw [enabled (by omega) r]
      cases b <;> simp [lead] at * <;> omega
    exact ih (by omega) (by cases b <;> rw [lead] at p <;> omega) _ e

theorem minimum (l : i+w.length=top h) :
    (∃ a∈series h n i w,a.m=i+lead w) ∧ ∀ a∈series h n i w,i+lead w≤a.m := by
  induction w generalizing i with
  | nil =>
    rw [List.length_nil] at l;rw [series,lead]
    simp [stage,l]
  | cons b w ih =>
    rw [List.length_cons] at l
    obtain ⟨⟨a,e,q⟩,z⟩ := ih (i:=i+1) (by omega)
    rw [series]
    cases b
    · rw [lead]
      exact ⟨⟨a,List.mem_cons.mpr (.inr e),by omega⟩,by
        intro c t
        rcases List.mem_cons.mp t with rfl|t
        · have := limited w
          change _≤top h;omega
        have := z c t;omega⟩
    rw [lead]
    refine ⟨⟨_,List.mem_cons_self,?_⟩,?_⟩
    · change min i (top h)=_;omega
    intro c t
    rcases List.mem_cons.mp t with rfl|t
    · change _≤min i (top h);omega
    have := z c t;omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
