import Rule30.BobbinLogicTailPrimeEpochMemoryPeriod

/-!
Arbitrarily large finite registers on the same 24-tick clock. Starting
from zero, every complete period moves the outermost high another 48
cells. A period of p visits is therefore impossible on 48p cells.
The doubling theorem supplies an intermediate width for every desired
power of two. This is a linear width bound in the number of states.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {s t : Tape} {n p i j k : Nat} {b c : Bool}

def empty : Tape := fun _ => false

def Edge (s : Tape) (n : Nat) := s n=true ∧ ∀j>n,s j=false

theorem Edge.move (h : Edge s n) (q : Carry) : Edge (fill q s) (n+2) := by
  constructor
  · rw [fill,push,h.2 _ (by omega),h.1];simp
  intro j hj
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
  rw [Nat.add_comm] at e
  subst j
  rw [fill,push,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]
  rfl

theorem Edge.walk (h : Edge s n) (a : Trace) :
    Edge (fillTrace a s) (n+2*a.length) := by
  induction a with
  | nil => exact h
  | cons q a ih =>
    rw [fillTrace,List.length_cons,show n+2*(a.length+1)=n+2*a.length+2 by omega]
    exact ih.move q

theorem edge (j : Nat) : Edge (age (j+1) empty) (48*j+47) := by
  have u : Edge (fill hot empty) 1 := by
    refine ⟨rfl,?_⟩
    intro k hk
    match k with
    | 0 | 1 => omega
    | k+2 => rfl
  induction j with
  | zero =>
    exact u.walk (digits "00202000202120121212220").reverse
  | succ j ih =>
    rw [step,show 48*(j+1)+47=48*j+47+48 by omega]
    exact ih.walk clock.reverse

theorem limit (h : Period empty n p) : n<48*p := by
  cases p with
  | zero => have := h.pos;omega
  | succ p =>
    by_cases e : n<48*(p+1)
    · exact e
    have v := h.cycle (48*p+47) (by omega)
    rw [(edge p).1] at v
    contradiction

theorem width (k : Nat) : ∃n≤48*2^k, Period empty n (2^k) := by
  obtain ⟨j,_,p,g⟩ := periods empty (48*2^k)
  have l := limit p
  have e : k≤j := by
    by_cases u : k≤j
    · exact u
    have v := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤k)
    omega
  exact g k e

theorem states (h : Period s n p) (e : Clear s) (l : 4≤n) :
    Same n (stored i b s) (stored j c s) ↔ b=c ∧ i%p=j%p := by
  rw [←h.same (i:=i) (j:=j)]
  exact retained e e l

/-- Width n is fixed by the desired capacity alone. On every cleared
register the whole prefix has this exact equivalence at the write tick. -/
theorem capacity (k : Nat) :
    ∃n≤48*2^(k+4), 4≤n ∧
      ∀i j b c, Same n (stored i b empty) (stored j c empty) ↔
        b=c ∧ i%2^(k+4)=j%2^(k+4) := by
  obtain ⟨n,l,h⟩ := width (k+4)
  have u : 4≤n := by
    by_cases u : 4≤n
    · exact u
    obtain ⟨m,r,g,_⟩ := periods empty n
    have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m≤3)
    have v := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤k+4)
    exact False.elim (h.early _ g.pos (by omega) g.cycle)
  exact ⟨n,l,u,fun _ _ _ _ => states h (fun _ _ => rfl) u⟩

end Field.Pair.Prime.Epoch.Half.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
