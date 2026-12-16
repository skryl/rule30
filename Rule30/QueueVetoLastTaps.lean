import Rule30.QueueVetoLastShape
import Rule30.CompassQueueBinaryEdge

/-! The calibrated two-tap test. The rank determines the sites
and the reference pair, independently of the command phase and
the remaining tape. These tests are conditional on a launch. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192
open Queue.Binary (digit elapsed)

def reference (c : Clock) (j : Nat) := c.row (c.offset (age j [true]) (j+3))

def pair (c : Clock) (j : Nat) (x : Row) := (x (c.tap (j+1)),x (c.tap (j+2)))

def signal (c : Clock) (j : Nat) (x : Row) := pair c j x=pair c j (reference c j)

variable {c : Clock} {j n : Nat} {u : Word}

private theorem low (e : c.E+n=age j u) :
    ∀ i<j+1,c.row n (c.tap i)=reference c j (c.tap i) := by
  let a := age j [true]
  have p : c.check (c.row n) a (j+1)=true :=
    (c.test ..).mpr (by unfold a;rw [e,digit,digit])
  have q : c.check (reference c j) a (j+1)=true := by
    rw [reference,c.test,c.offset_age,
      show j+3=j+1+2 by omega,Nat.pow_add 2 (j+1),Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
  intro i l
  have y : c.tap i≤c.d := by unfold Clock.tap;omega
  exact (((c.band ..).mp p) _ (c.decreasing l) y).trans
    (((c.band ..).mp q) _ (c.decreasing l) y).symm

theorem inspect (e : c.E+n=age j u) :
    signal c j (c.row n) ↔ mark u := by
  have q : c.check (c.row n) (age j [true]) (j+3)=true ↔ mark u := by
    rw [c.test,e,age,age,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) h,
      fun h => congrArg (2^j * ·) h⟩
  rw [←q,signal,pair,pair,Prod.mk.injEq]
  constructor
  · rintro ⟨f,g⟩
    apply (c.residue ..).mpr
    apply Queue.Binary.same_taps
    intro i l
    rcases (show i<j+1 ∨ i=j+1 ∨ i=j+2 by omega) with h|rfl|rfl
    · exact low e i h
    · exact f
    exact g
  intro p
  have h := (c.band ..).mp p
  exact ⟨h _ (c.decreasing (by omega)) (by unfold Clock.tap;omega),
    h _ (c.decreasing (by omega)) (by unfold Clock.tap;omega)⟩

def tick (p : Program) (w : Word) (j : Nat) := elapsed (expand p) (input w) j

variable {p : Program} {w : Word}
theorem command (e : c.E=age 0 (input w)) (l : live (expand p) (input w) j) :
    signal c j (c.row (tick p w j)) ↔ Final (path p w j) :=
  (inspect (Queue.Binary.reaches e l).2.1).trans
    ((shaped p w j).exact.1.trans (shaped p w j).exact.2)

theorem eventually (e : c.E=age 0 (input w)) :
    (∃j,live (expand p) (input w) j ∧ signal c j (c.row (tick p w j))) ↔
      Halts next halted (initial p w) := by
  constructor
  · rintro ⟨j,l,h⟩
    refine (halting p w).mp ⟨j+1,?_⟩
    change halted (path p w (j+1))
    rw [path_next]
    exact ((command e l).mp h).2
  rintro ⟨j,h⟩
  have f : ∀ k,halted (state p w k) → ∃i,live p w i ∧ halted (state p w i) := by
    intro k
    induction k with
    | zero => exact fun q => ⟨0,fun _ t => (Nat.not_lt_zero _ t).elim,q⟩
    | succ k ih =>
      intro q
      by_cases r : halted (state p w k)
      · exact ih r
      exact ⟨k+1,running r,q⟩
  obtain ⟨i,g,d⟩ := f j h
  have a := through i g
  have b : live (expand p) (input w) (4*i) := fun j t => a j (by omega)
  refine ⟨4*i,b,(command e b).mpr ⟨a _ (by omega),?_⟩⟩
  rw [←path_next]
  exact (stopped p w i).mpr d

end Rule30.QueueVeto.Last
