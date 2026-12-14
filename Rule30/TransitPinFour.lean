import Rule30.TransitPinPhysical
import Rule30.CompassFourProgram

/-!
Four independent data bits supporting all 32,768 possible triangular
updates need a span of at least six sites at a common tick. The physical
512-tick library attains the bound, even restoring the whole program.
-/
namespace Rule30.Controlled.Exact.Lift.Pins
open Arithmetic Rotor.Front.Pair.Compass

def four : Tape := fun j => decide (j=0 ∨ j=1 ∨ j=4 ∨ j=5)

private def wire (d b a : Bool) : Tape
  | 0 => d
  | 1 => b
  | 4 => a
  | _ => false

private def data (x : Tape) : Four.State := ⟨x 0,x 1,x 4,x 5⟩

private def instruction (a : Nat → Test) : Four.Program where
  d := a 0 (wire false false false)
  b d := a 1 (wire d false false)
  a d b := a 4 (wire d b false)
  c d b u := a 5 (wire d b u)

private theorem instruction_apply {a : Nat → Test} (h : Commands 6 four a) (x : Tape) :
    (instruction a).apply (data x) =
      ⟨x 0 ^^ a 0 x,x 1 ^^ a 1 x,x 4 ^^ a 4 x,x 5 ^^ a 5 x⟩ := by
  have d := h 0 (by decide) rfl (wire false false false) x (fun i lt _ => by omega)
  have b := h 1 (by decide) rfl (wire (x 0) false false) x (fun i lt _ => by
    rw [show i=0 by omega];rfl)
  have u := h 4 (by decide) rfl (wire (x 0) (x 1) false) x (fun i lt p => by
    simp [four] at p
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl)
  have c := h 5 (by decide) rfl (wire (x 0) (x 1) (x 4)) x (fun i lt p => by
    simp [four] at p
    rcases (show i=0 ∨ i=1 ∨ i=4 by omega) with rfl|rfl|rfl <;> rfl)
  simp only [Four.Program.apply,instruction,data,d,b,u,c]

private theorem ready (k : Four.Key) (x : Tape) :
    Four.Ready (plant 6 four (Four.seed k (data (fun _ => false))) 5 x) k (data x) := by
  intro i
  by_cases p : i<6
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [plant,if_neg (by omega),Four.seed.ready _ _ i,show i=i-6+6 by omega]
  rfl

/-- This common-clock example uses actual Rule 30 evolution on blank
tails. The choice of program is independent of all four input bits. -/
theorem library_four : Circuit 6 four := by
  refine ⟨512,fun a h => ?_⟩
  let k := (instruction a).compile
  refine ⟨Four.seed k (data (fun _ => false)),5,fun x j _ p => ?_⟩
  have e := (ready k x).next.bits
  unfold k at e ⊢
  rw [Four.Program.correct,instruction_apply h] at e
  simp [four] at p
  rcases p with rfl|rfl|rfl|rfl
  · have h0 := congrArg Four.State.d e
    simp only [Four.read,Ruler.frame] at h0
    exact h0
  · have h0 := congrArg Four.State.b e
    simp only [Four.read,Ruler.frame] at h0
    exact h0
  · have h0 := congrArg Four.State.a e
    simp only [Four.read,Ruler.frame] at h0
    exact h0
  · have h0 := congrArg Four.State.c e
    simp only [Four.read,Ruler.frame] at h0
    exact h0

theorem minimum_four :
    (∃ b, Circuit 6 b ∧ (report b 6).count=4) ∧
    ∀ m b, Circuit m b → 4≤(report b m).count → 6≤m :=
  ⟨⟨four,library_four,rfl⟩,fun _ _ h => h.four⟩

end Rule30.Controlled.Exact.Lift.Pins
