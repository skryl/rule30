import Rule30.CanalAncestryTest

/-! Finite proofs excluding a header after a quiet wait. A proof can
split on an unknown cell or discharge all four single-step ancestors.
Smaller forbidden prefixes can be shared between many branches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
open Packet

structure Block where
  phase : Nat
  wait : Nat
  width : Nat
  word : Nat

def Block.Sound (a : Block) :=
  ∀ ⦃x : Row⦄ ⦃b : Int⦄ ⦃p t : Nat⦄, Lower x b p → Quiet x b t →
    (p+t)%13=a.phase → a.wait≤t → Has (run x t) (b+1) a.width a.word → False

def Block.covers (a : Block) (phase wait width word : Nat) :=
  (a.phase == phase) && decide (a.wait≤wait) && decide (a.width≤width) &&
    agree a.width word a.word

variable {x : Row} {b : Int} {p t n v k : Nat} {a : Block}

theorem Block.reject (s : a.Sound) (l : Lower x b p) (q : Quiet x b t)
    (d : k≤t) (h : Has (run x t) (b+1) n v)
    (c : a.covers ((p+t)%13) k n v=true) : False := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
  exact s l q c.1.1.1.symm (Nat.le_trans c.1.1.2 d) (h.replace c.1.2 c.2)

def longer (a : Block) (z : Bool) :=
  Plan.Packed.join 1 a.width a.word z.toNat

theorem Block.branch (f : Bool → Block) (s : ∀ z,(f z).Sound)
    (c : ∀ z,(f z).covers a.phase a.wait (a.width+1) (longer a z)=true) :
    a.Sound := by
  intro x b p t l q e d h
  let z := run x t (b+1+↑a.width)
  have r : Has (run x t) (b+1+↑a.width) 1 z.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    change z.toNat.testBit 0=z
    cases z <;> decide
  apply Block.reject (s z) l q d (h.append r)
  rw [e]
  exact c z

def before (a : Block) := (a.phase+12)%13

def plausible (a : Block) (y : Nat) :=
  (y.testBit 0 == clock (before a)) && (clock (before a) || !y.testBit 1)

theorem Block.backward (r : 0<a.wait) (f : Nat → Block)
    (c : ∀ z∈[0,1,2,3],
       let y := pull a.word a.width z
       plausible a y=true → (f z).Sound ∧
       (f z).covers (before a) (a.wait-1) (a.width+1) (y >>> 1)=true) :
    a.Sound := by
  intro x b p t l q e d h
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨z,hz,zz⟩ := tailPair (run x t) (b+↑a.width)
    have w := reconstruct (x:=run x t) (b:=b) h zz
    have u : Quiet x b t := fun i h => q i (by omega)
    have g : (p+t)%13=before a := by unfold before; omega
    have v := ((wall l u).phase (u:=before a) (by rw [g,before,Nat.mod_mod])).current
    have m := q t (by omega)
    have k : plausible a (pull a.word a.width z)=true := by
      rw [plausible,Bool.and_eq_true,beq_iff_eq]
      constructor
      · simpa only [Int.natCast_zero,Int.add_zero,v] using w 0 (by omega)
      rw [w 1 (by omega),Int.natCast_one,←v]
      rw [hit] at m
      cases i : run x t b <;> cases j : run x t (b+1) <;> simp [i,j] at *
    obtain ⟨s,zs⟩ := c z hz k
    rw [←g] at zs
    apply Block.reject s l u (by omega) _ zs
    intro i hi
    rw [Nat.testBit_shiftRight,w _ (by omega)]
    congr 1
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
