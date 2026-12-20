import Rule30.BobbinLogicReturnUniformBase
import Rule30.ForwardLoomBobbinExact

/-!
Four bases, up to powers prime to five, handle every possible pair
of nonzero residues. On each of the five length-three cycles, the
25th power has a section of nonzero shift and nonzero mass.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (rep below)
open Branch (jump weight Match)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def ratio (d m : Digit) := m*d*d*d

def basis (r : Digit) : Tape :=
  match r.val with
  | 1 => [0,0,4,3,4]
  | 2 => [0,0,2,3,4,4]
  | 3 => [0,3,3,1,4,4]
  | _ => [0,3,4,1]

def power (d m : Digit) : Digit := if ratio d m = 3 then d*3 else d

def seed (d m : Digit) := rep (basis (ratio d m)) (power d m).val

theorem pair_of_seed : ∀ d m : Digit, d ≠ 0 → m ≠ 0 →
    jump (seed d m) = d ∧ weight (seed d m) = m := by decide +kernel

def child (b : Tape) (i : Digit) := below (rep b 25) (point i)

theorem ready (r i : Digit) : Good (child (basis r) i) := by
  simp only [child, point, below, ← Exact.sendFast.eq]
  decide +revert +kernel

theorem copies_good (b : Tape) (k : Digit) (h : Good b) (k0 : k ≠ 0) :
    Good (rep b k.val) := by
  have t (n : Nat) : weight (rep b n) = phase n * weight b := by
    induction n with
    | zero => exact (show ∀ d : Digit, 0 = 0*d by decide) _
    | succ n ih =>
      rw [rep, Branch.joinWeight, ih, phase.add]
      exact (show ∀ a b : Digit, a + b*a = (b+1)*a by decide) _ _
  have ok (z : Digit) : z≠0 → phase k.val*z≠0 := by decide +revert
  rw [Good, add, t]
  exact ⟨ok _ h.1,ok _ h.2⟩

theorem propagate (d m : Digit) (a : d ≠ 0) (_ : m ≠ 0) (i : Digit) :
    Good (child (seed d m) i) := by
  have e : power d m ≠ 0 := by decide +revert
  let b := basis (ratio d m)
  have f := (Affine.multiply (Affine.three b 0 0 i) (power d m).val).2
  rw [child, seed, ← Action.rep.mul, Nat.mul_comm, Action.rep.mul]
  change Good (below (rep (rep b 25) (power d m).val) [0,0,i])
  rw [f]
  exact copies_good _ _ (ready _ _) e

theorem choice (w : Tape) (h : Good w) :
    ∃ b, Match b w ∧ Good b ∧ ∀ i, Good (child b i) := by
  let b := seed (jump w) (weight w)
  have e : Match b w := pair_of_seed _ _ h.1 h.2
  exact ⟨b,e,⟨e.1.symm ▸ h.1,e.2.symm ▸ h.2⟩,propagate _ _ h.1 h.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
