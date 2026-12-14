import Rule30.RayListenVisit

/-! Effective visit times and the recurrent two-register update. -/
namespace Rule30.Listen
open Ruler (frame)

def seek (x : Row) (j : Int) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if frame x t j then 1+seek x j (t+1) n else 0

def gap (x : Row) (j : Int) (p t : Nat) := seek x j (t+1) p

def start (x : Row) (j : Int) (p b : Nat) : Nat → Nat
  | 0 => b + seek x j b p
  | n+1 =>
    let t := start x j p b n
    t+1+gap x j p t

def state (x : Row) (j : Int) (p b : Nat) : Nat → Pair
  | 0 => data x j (start x j p b 0)
  | n+1 =>
    let t := start x j p b n
    step (frame x t (j+1)) (gap x j p t) (state x j p b n)

variable {x : Row} {j : Int} {p t n : Nat}

private theorem first (t n : Nat) (a : ∃ k≤n, Available x j (t+k)) :
    let s := seek x j t n
    s≤n ∧ Closed x j t s ∧ Available x j (t+s) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨k,u,z⟩:=a
    have e : k=0 := by omega
    subst k
    exact ⟨Nat.le_refl _,fun i hi => False.elim (Nat.not_lt_zero i hi),z⟩
  | succ n ih =>
    dsimp only [seek]
    cases h : frame x t j with
    | false => simp [Closed,Available,h]
    | true =>
      obtain ⟨k,u,z⟩:=a
      cases k with
      | zero => simp [Available,h] at z
      | succ k =>
        rw [show t+(k+1)=t+1+k by omega] at z
        obtain ⟨hi,shut,ready⟩ := ih (t+1) ⟨k,by omega,z⟩
        simp only [if_true,← Nat.add_assoc]
        refine ⟨by omega,?_,ready⟩
        intro i lt
        cases i with
        | zero => simpa using h
        | succ i => rw [show t+(i+1)=t+1+i by omega]; exact shut i (by omega)

namespace Clock
variable (h : Clock x j p)
include h

theorem open_by (t : Nat) :
    let s := seek x j t p
    s≤p ∧ Closed x j t s ∧ Available x j (t+s) := by
  apply first
  cases e : frame x t j with
  | false => exact ⟨0,Nat.zero_le _,by simpa [Available] using e⟩
  | true => exact ⟨p,Nat.le_refl _,by simp [Available,h.flip,e]⟩

theorem visit (e : Available x j t) : Visit x j t (gap x j p t) :=
  ⟨e,(h.open_by (t+1)).2.1,(h.open_by (t+1)).2.2⟩

theorem schedule (b n : Nat) :
    let t := start x j p b n
    b+n ≤ t ∧ t ≤ b+p+(1+p)*n ∧
      Visit x j t (gap x j p t) ∧ gap x j p t≤p := by
  have v (u : Nat) : gap x j p u ≤ p := (h.open_by _).1
  induction n with
  | zero =>
    have a := h.open_by b
    dsimp only [start]
    exact ⟨by omega,by simp;exact a.1,h.visit a.2.2,v _⟩
  | succ n ih =>
    dsimp only [start] at ih ⊢
    rw [Nat.mul_succ]
    exact ⟨by omega,by omega,h.visit ih.2.2.1.next,v _⟩

theorem runs (b n : Nat) : data x j (start x j p b n)=state x j p b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start,state]
    exact ((h.schedule b n).2.2.1.recurrence).trans (by rw [ih])

theorem covers (b : Nat) (lo : b≤t) (e : Available x j t) :
    ∃ n≤t-b, start x j p b n=t := by
  have first_le : start x j p b 0≤t := by
    by_cases lt : t<b+seek x j b p
    · have hi := (h.open_by b).2.1 (t-b) (by omega)
      rw [show b+(t-b)=t by omega] at hi
      unfold Available at e
      simp [e] at hi
    rw [start]
    omega
  have up (n : Nat) (a : start x j p b n≤t) (ne : start x j p b n≠t) :
      start x j p b (n+1)≤t := by
    let u := start x j p b n
    have low : u<t := by unfold u;omega
    by_cases lt : t<u+1+gap x j p u
    · have hi := (h.schedule b n).2.2.1.between (t-(u+1)) (by change _ < gap x j p u;omega)
      change frame x (u+1+(t-(u+1))) j=true at hi
      rw [show u+1+(t-(u+1))=t by omega] at hi
      unfold Available at e
      simp [e] at hi
    exact Nat.le_of_not_gt lt
  apply Classical.byContradiction
  intro no
  have always (n : Nat) (a : n≤t-b+1) : start x j p b n≤t := by
    induction n with
    | zero => exact first_le
    | succ n ih => exact up n (ih (by omega)) (fun bad => no ⟨n,by omega,bad⟩)
  have z:=always (t-b+1) (Nat.le_refl _)
  have q:=(h.schedule b (t-b+1)).1
  omega

end Clock
end Rule30.Listen
