import Rule30.RayListenUse
import Rule30.RayListenPower
import Rule30.TransitFrontTruth

/-!
A single orbit has listeners at every positive carry level. At all
sufficiently deep levels all four command pairs occur at actual visits,
simultaneously with any finite word on higher carry rays. Each joint
condition returns on an infinite arithmetic progression.
-/
namespace Rule30.Listen
open Arithmetic (Tape)
open Ruler (frame)
open Transit.Front (Rays)
open Center (Edge)

def Command (x : Row) (r : Nat → Int) (i t : Nat) (a b : Bool) (n : Nat) (w : Tape) :=
  let j := r i
  let p := 2^i
  (∃ q, start x j p 0 q=t) ∧
  frame x t (j+1)=a ∧ frame x t (j+2)=b ∧
  (∀ k<n, frame x t (r (i+(k+1)))=w k) ∧
  data x j (t+1)=issue a (data x j t) ∧
  (gap x j p t=0 ↔ a=false ∧ b=false)

def All (x : Row) (r : Nat → Int) (i : Nat) :=
  ∀ a b, ∃ t, ∀ n w, ∃ m, m<2^(n+1) ∧
    ∀ d, Command x r i (t+2^i*(m+2^(n+1)*d)) a b n w

variable {x : Row} {l u : Int} {r : Nat → Int} {i : Nat}

theorem commands (h : Rays x 1 r) (e : Edge x l) (far : r (i+1)+16≤l) :
    All x r (i+1) := by
  intro a b
  obtain ⟨t,all⟩ := h.full e far a b
  refine ⟨t,fun n w => ?_⟩
  let z : Tape := fun k => match k with
    | 0 => false
    | k+1 => w k
  obtain ⟨m,lt,seen⟩ := all n z
  refine ⟨m,lt,fun d => ?_⟩
  specialize seen d
  simp only [Nat.one_mul] at seen
  obtain ⟨c,f,raw,_⟩ := seen
  have low : Available x (r (i+1)) (t+2^(i+1)*(m+2^(n+1)*d)) := raw 0 (Nat.zero_le _)
  obtain ⟨q,_,v⟩ := (listening h i).covers 0 (Nat.zero_le _) low
  refine ⟨⟨q,v⟩,c,f,fun k hk => raw (k+1) hk,?_,?_⟩
  · rw [low.gate,c]
  · rw [((listening h i).visit low).immediate,c,f]

theorem bank (e : Edge x l) (stop : ∀ j>u, x j=false) :
    ∃ r, Rays x 1 r ∧ ∀ i : Nat,
      Clock x (r (i+1)) (2^(i+1)) ∧ r (i+1)≤u-↑(i+1) ∧
      (u+16≤l+↑(i+1) → All x r (i+1)) := by
  obtain ⟨r,h,v⟩ := Transit.Front.finite e stop 1 (by decide)
  refine ⟨r,h,fun i => ?_⟩
  have a := h.upper (i+1)
  have b := v 0
  exact ⟨listening h i,by omega,fun _ => commands h e (by omega)⟩

end Rule30.Listen
