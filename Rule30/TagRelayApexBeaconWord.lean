import Rule30.TagRelayApexBeaconPrefix

/-! A fixed rolling test on site −884. Seven initial samples recognize the event on a clean prefix. Nine or fourteen additional high samples exclude every alignment in the unconstrained gap before the next launch. -/
namespace Rule30.TagRelay.Apex.Beacon
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fixed (tone baseline)
open Fir (view)
set_option Elab.async false

def width (wide : Bool) := if wide then 5242 else 3286
def spins (wide : Bool) := if wide then 100 else 15
def probes (wide : Bool) : List Nat :=
  [88,488,889,1290,1687,2086,2487,2888,3285] ++
    if wide then [3644,4041,4442,4843,5241] else []
def distanceMax (wide : Bool) := if wide then 5218 else 3263
def word (j : Nat) := tone 5 (2109+j)
def needed (wide dense : Bool) (j : Nat) := dense=true ∨ j≤6 ∨ j∈probes wide
def found (wide dense : Bool) (x : Row) (t : Nat) :=
  ∀j,j<width wide → needed wide dense j → run x (t+j) sensor=word j

variable {x : Row} {t s : Nat} {wide dense : Bool}

theorem size (wide : Bool) : 7≤width wide ∧ width wide≤5242 := by cases wide <;> decide

theorem denseTest (wide : Bool) (x : Row) (t : Nat) :
    found wide true x t ↔ ∀j,j<width wide → run x (t+j) sensor=word j := by
  simp [found,needed]

theorem front (g : found wide dense x t) (b : Nat → Bool) (s : Nat)
    (h : ∀j,j≤6 → run x (t+j) sensor=b (s+j)) :
    Fixed.signature b s=true := by
  have m (j : Nat) (l : j≤6) : b (s+j)=word j :=
    (h _ l).symm.trans (g _ (by have := size wide;omega) (Or.inr (Or.inl l)))
  have u : b s=word 0 := m 0 (by decide)
  rw [Fixed.signature,u,m 1 (by decide),m 2 (by decide),m 3 (by decide),
    m 4 (by decide),m 5 (by decide),m 6 (by decide)]
  decide +kernel

theorem high (wide : Bool) (j : Nat) (h : j∈probes wide) :
    j<width wide ∧ word j=true := by
  have d : (probes wide).all (fun n => decide (n<width wide) && word n)=true := by
    cases wide <;> decide +kernel
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp d j h

theorem cover (wide : Bool) (d : Nat) (l : 1≤d) (u : d≤distanceMax wide) :
    ∃j,j∈probes wide ∧ d+22≤j ∧ j≤d+422 := by
  cases wide <;> simp [probes,distanceMax] at * <;> omega

theorem gap (g : found wide dense x t) (l : t<s) (u : s≤t+distanceMax wide)
    (h : ∀j,22≤j → j≤422 → run x (s+j) sensor=false) : False := by
  obtain ⟨j,a,b,c⟩ := cover wide (s-t) (by omega) (by omega)
  have q := high _ _ a
  have v := (g _ q.1 (Or.inr (Or.inr a))).trans q.2
  rw [show t+j=s+(t+j-s) by omega,h _ (by omega) (by omega)] at v
  contradiction

end Rule30.TagRelay.Apex.Beacon
