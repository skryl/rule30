import Rule30.TransitFrontRegister

/-!
At every sufficiently high storage ray a single orbit displays the full
Rule 30 truth table. Both neighboring inputs appear together with any
prescribed finite word of stored bits starting at the target. Each choice
returns infinitely often. No cell is set by an observer.
-/
namespace Rule30.Transit.Front
open Ruler Arithmetic
open Center (Edge)

variable {x : Row} {a : Int} {p : Nat} {r : Nat → Int}

/-- The low bit of the sampled register is the actual rule target.
The other requested bits can have any values at the very same tick. -/
def Case (x : Row) (r : Nat → Int) (i n : Nat) (b c : Bool) (w : Tape) (u : Nat) :=
  frame x u (r i+1)=b ∧ frame x u (r i+2)=c ∧
    (∀ k, k≤n → frame x u (r (i+k))=w k) ∧
    frame x (u+1) (r i)=localRule (w 0) b c

def Complete (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) :=
  ∀ b c, ∃ t : Nat, ∀ n w, ∃ m, m<2^(n+1) ∧
    ∀ d, Case x r i n b c w (t+p*2^i*(m+2^(n+1)*d))

theorem Rays.full (h : Rays x p r) (e : Edge x a) {i : Nat} (far : r i+16≤a) :
    Complete x p r i := by
  intro b c
  obtain ⟨t,_,_,l,u⟩ := pairs (j:=r i+1) e (by omega) b c
  rw [show r i+1+1=r i+2 by omega] at u
  refine ⟨t,fun n w => ⟨_,(h.finds i t (n+1) w).1,fun d => ?_⟩⟩
  let v := find x p r i t w (n+1)+2^(n+1)*d
  let s := t+p*2^i*v
  have b1 : frame x s (r i+1)=b := (h.right i t v (by omega)).trans l
  have c2 : frame x s (r i+2)=c := (h.right i t v (by omega)).trans u
  have raw (k : Nat) (le : k≤n) : frame x s (r (i+k))=w k := h.appears i t (n+1) d w k (by omega)
  refine ⟨b1,c2,raw,?_⟩
  have low : frame x s (r i)=w 0 := raw 0 (Nat.zero_le _)
  change frame x (s+1) (r i) = _
  rw [add]
  change localRule (frame x s (r i+1-1)) (frame x s (r i+1)) (frame x s (r i+1+1)) = _
  rw [Int.add_sub_cancel,low,b1,show r i+1+1=r i+2 by omega,c2]

/-- Universal over nonempty finite patches on blank tails. -/
theorem complete (e : Edge x a) {b : Int} (stop : ∀ j>b, x j=false) :
    ∃ r, Rays x 1 r ∧ ∀ i : Nat, b+16≤a+↑i → Complete x 1 r i := by
  obtain ⟨q,h,u⟩ := finite e stop 1 (by decide)
  refine ⟨q,h,fun i le => h.full e ?_⟩
  have := h.upper i
  have := u 0
  omega

end Rule30.Transit.Front
