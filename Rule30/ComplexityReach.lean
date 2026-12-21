import Rule30.ComplexityGate
import Rule30.ComplexityWalk

/-! Graph reachability by repeated Boolean matrix squaring with a
single raw answer. For N=2^k vertices each squaring takes k+1 levels.
This costs quasipolynomially many explicit cells for all paths. -/
namespace Rule30.Complexity.Uniform.Reach
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option Elab.async false

abbrev Vertex (k : Nat) := Fin (2^k)
abbrev Edge (k : Nat) := Vertex k × Vertex k

variable {α : Type} {k d : Nat}

def lower (i : Vertex k) : Vertex (k+1) := ⟨i.val, by rw [Nat.pow_succ]; omega⟩
def upper (i : Vertex k) : Vertex (k+1) := ⟨2^k+i.val, by rw [Nat.pow_succ]; omega⟩

def collect : (w : Nat) → (Vertex w → Gate α d) → Gate α (d+w)
  | 0, f => f ⟨0,by decide⟩
  | w+1, f => Gate.branch true (collect w (f ∘ lower)) (collect w (f ∘ upper))

theorem choose (v : α → Bool) (w : Nat) (f : Vertex w → Gate α d) :
    (collect w f).eval v=true ↔ ∃i,(f i).eval v=true := by
  induction w with
  | zero =>
    rw [collect]
    refine ⟨fun h => ⟨_,h⟩,?_⟩
    rintro ⟨i,h⟩
    have sub : i=⟨0,by decide⟩ := Fin.ext (by have q : i.val<1 := i.isLt;omega)
    rw [←sub]
    exact h
  | succ w ih =>
    rw [collect,Gate.combine,if_pos rfl,Bool.or_eq_true,ih,ih]
    constructor
    · rintro (⟨i,h⟩|⟨i,h⟩)
      · exact ⟨lower i,h⟩
      exact ⟨upper i,h⟩
    rintro ⟨i,h⟩
    by_cases p : i.val<2^w
    · exact .inl ⟨⟨i.val,p⟩,h⟩
    have u := Nat.lt_of_lt_of_eq i.isLt (Nat.pow_succ 2 w)
    let a : Vertex w := ⟨i.val-2^w,by omega⟩
    have sub : upper a=i := Fin.ext (by simp only [upper,a];omega)
    exact .inr ⟨a,by rw [Function.comp_apply,sub];exact h⟩

def depth (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => depth k t+1+k

theorem levels (k t : Nat) : depth k t=(1+k)*t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [depth,ih,Nat.mul_succ,Nat.add_assoc]

def network (k : Nat) : (t : Nat) → Vertex k → Vertex k → Gate (Edge k) (depth k t)
  | 0,x,z => .leaf (if x=z then .o else .x (x,z)) false
  | t+1,x,z => collect k (fun y => Gate.branch false (network k t x y) (network k t y z))

variable (g : Edge k → Bool) (x z : Vertex k)

theorem square (t : Nat) :
    (network k t x z).eval g=true ↔ Within g (2^t) x z := by
  induction t generalizing x z with
  | zero =>
    rw [network,Nat.pow_zero,single]
    by_cases h : x=z <;> simp [Gate.eval,load,h]
  | succ t ih =>
    rw [network,choose,Nat.pow_succ,double]
    simp only [Gate.combine,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,ih]

def time (k t : Nat) := clock (Tree.size (depth k t))

theorem cost (k t : Nat) : time k t = 12+122040*(4*2^k*2^k)^t := by
  rw [time,Tree.ticks,levels,Nat.pow_mul,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
  rw [←Nat.mul_pow]

theorem physical (t : Nat) :
    Balanced.predict (time k t) (fun j => load g ((network k t x z).wire j.val))=true ↔
      Within g (2^t) x z := by
  rw [time,Gate.physical,square]

theorem allPaths :
    Balanced.predict (time k k) (fun j => load g ((network k k x z).wire j.val))=true ↔
      Path g x z := by
  rw [physical,bounded]

end Rule30.Complexity.Uniform.Reach
