import Rule30.TransitParity
import Rule30.TransitFullGate
import Rule30.SelectorTable

/-!
A reversible single-copy version of Boolean completeness. The selected
function toggles the target. All other bits, including one freely chosen
scratch bit next to the target, are restored at that same time.

The quantifiers here are stronger than ordinary single-copy completeness.
We give an equivalence with an open dynamical question, not an unconditional
proof of either assertion.
-/

namespace Rule30.Transit.SingleCopy
open Arithmetic
open Selector (Address Table)

def inputs (k : Nat) (a : Tape) : Address k := fun j => a j.val

def result {k : Nat} (f : Table k) (a : Tape) (i : Nat) :=
  if i = k+1 then a i ^^ f (inputs k a) else a i

def Gates : Prop :=
  ∀ k, ∃ x : X, ∀ f : Table k, ∃ t : Nat, ∀ a i, i<k+2 →
    run (seed (k+2) x a) t (t-(i:Int)) = result f a i

/-- Just one toggle per width, with initial target low. -/
def Toggle : Prop :=
  ∀ k, ∃ (x : X) (t : Nat), ∀ (a : Tape), a (k+1)=false → ∀ i, i<k+2 →
    run (seed (k+2) x a) t (t-(i:Int)) = if i=k+1 then true else a i

theorem universal (p : Physical) : Gates := by
  intro k
  obtain ⟨x,h⟩ := p (k+2)
  refine ⟨x,fun f => ?_⟩
  let g := f ∘ inputs k
  have s : Controlled.Small k g := by
    intro a b eq
    exact congrArg f (funext fun j => eq j.val j.isLt)
  obtain ⟨t,e⟩ := h ((Controlled.Exact.compile k g s).program.word (k+2))
  exact ⟨t,fun a i hi => (e a i hi).trans (Controlled.Exact.computes k g s _ a i hi)⟩

theorem Gates.toggle (p : Gates) : Toggle := by
  intro k
  obtain ⟨x,h⟩ := p k
  obtain ⟨t,e⟩ := h (fun _ => true)
  refine ⟨x,t,fun a low i hi => ?_⟩
  rw [e a i hi,result]
  split
  · subst i;rw [low];rfl
  · rfl

theorem Toggle.local (p : Toggle) : LocalFlip := by
  intro k b
  obtain ⟨x,t,h⟩ := p k
  let a := reversed (k+2) (cons false b)
  let z := data (k+2) a x
  have start : Near (k+2) (cons false b) z := data_agree (fun _ _ => rfl) x
  have endAt : Near (k+2) (cons true b) (steps z t) := by
    unfold z
    rw [steps_data]
    apply data_agree
    intro i hi
    rw [← register _ _ _ _ _ hi,h]
    · by_cases e : i=k+1
      · subst i;rw [if_pos rfl]; simp [reversed,cons]
      · rw [if_neg e]
        change (cons true b).val (k+2-1-i) = (cons false b).val (k+2-1-i)
        rw [show k+2-1-i=(k-i)+1 by omega]
        rfl
    · simp [a,reversed,cons]
    · exact hi
  have id : z=cons false (tail z) := by
    have low : false = z.val 0 := start 0 (by omega)
    rw [low,cons_tail]
  refine ⟨tail z,t,Near.mono (Near.tail start) (by omega),?_,?_⟩
  · have eq : tail (steps z t) = steps (tail z) t := by
      clear h endAt
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg next ih
    rw [← eq]
    exact Near.mono (Near.tail endAt) (by omega)
  · rw [← id]
    exact (endAt 0 (by omega)).symm

theorem gates_iff : Gates ↔ Toggle :=
  ⟨Gates.toggle,fun h => universal (physical_iff_localFlip.mpr h.local)⟩

theorem transitive_iff : Transitive ↔ Gates :=
  ⟨fun h => universal (physical_iff.mpr h),fun h => localFlip_iff.mp h.toggle.local⟩

theorem odd_iff : Cuts.OddReturn ↔ Gates := Cuts.odd_iff.trans transitive_iff

end Rule30.Transit.SingleCopy
