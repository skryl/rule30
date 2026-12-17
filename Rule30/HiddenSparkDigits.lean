import Rule30.HiddenSparkMemory
import Rule30.TransitLagWrite

/-!
One activated tape displays every finite binary word in its digits.
These are raw cells. A word recurs on a fixed arithmetic progression
of dates. An individual digit can persistently control a later write.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)
open Ruler.Tapped.Flow (Bits Digital)
open Transit

noncomputable def address (w : Data) (i : Nat) :=
  Classical.choose (digit w i)

noncomputable def bank (w : Data) : Bits :=
  fun k i => frame (seed w true true) (68*k) (address w i)

theorem protectedBit (w : Data) (i : Nat) :
    Digit (seed w true true) (period i) (address w i) :=
  (Classical.choose_spec (digit w i)).2

theorem decreasing (w : Data) (i : Nat) : address w (i+1)<address w i :=
  (protectedBit w i).next (protectedBit w _)

theorem location (w : Data) (i : Nat) : address w i≤139-↑i :=
  (protectedBit w i).position w

theorem digital (w : Data) : Digital (bank w) := by
  intro i k
  rw [bank,bank,Nat.mul_add]
  exact (protectedBit w i).flip _

theorem every (w : Data) (n : Nat) (v : Nat → Bool) :
    ∃ k, k<2^n ∧ ∀ d i : Nat, i<n →
      run (seed w true true) (68*(k+2^n*d))
        (address w i+↑(68*(k+2^n*d):Nat))=v i :=
  Lag.assign (digital w) n v

theorem gates (w : Data) {i j n : Nat} (l : i<j) (u : j<n) :
    Lag.Gate (bank w) i j n :=
  Lag.operation (digital w) l u

variable {x : Row} {j : Int} {p : Nat}

theorem Digit.visible (h : Digit x p j) (t : Nat) :
    ∃ u : Nat, t≤u ∧ u≤t+p+1 ∧ frame x u (j-1)=false := by
  by_cases a : frame x t (j-1)=false
  · exact ⟨t,by omega,by omega,a⟩
  by_cases b : frame x (t+p) (j-1)=false
  · exact ⟨t+p,by omega,by omega,b⟩
  have z (n : Nat) (v : frame x n (j-1)≠false) (u : frame x n j=true) :
      frame x (n+1) (j-1)=false := by
    rw [advance,Int.sub_add_cancel,u,localRule]
    cases q : frame x n (j-1) <;> first | rfl | contradiction
  cases g : frame x t j
  · exact ⟨t+p+1,by omega,by omega,z _ b (by rw [h.flip,g];rfl)⟩
  exact ⟨t+1,by omega,by omega,z _ a g⟩

theorem Digit.causal (h : Digit x p j) (t : Nat) :
    ∃ u : Nat, t≤u ∧ u≤t+p+1 ∧
      let y := put (frame x u) j (!frame x u j)
      frame y 1 (j-2) ≠ frame x (u+1) (j-2) ∧
        ∀ n, frame y n j≠frame x (u+n) j := by
  obtain ⟨u,a,b,r⟩ := h.visible t
  refine ⟨u,a,b,?_⟩
  intro y
  constructor
  · rw [advance,advance,Ruler.origin,show j-2+1=j-1 by omega,Int.sub_add_cancel]
    simp [y,put,r,show j-2≠j by omega,show j-1≠j by omega,localRule]
  have f : Rightmost y (frame x u) j := by
    constructor
    · simp [y,put]
    intro i g
    simp [y,put,show i≠j by omega]
  intro n
  rw [Ruler.add]
  exact (Ruler.front f n).1

end Rule30.HiddenSpark
