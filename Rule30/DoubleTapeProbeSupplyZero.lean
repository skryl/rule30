import Rule30.DoubleTapeProbeSupplySignal

/-! A live zero test for arbitrary stored material. The test is
constancy of one physical ray for a fixed number of ticks.
Its threshold is independent of the data or how long they have
already been in flight. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

def Sealed (x : Row) (t : Nat) := ∀ j> -8, x j=frame zero t j
def Empty (x : Row) (t k : Nat) := ∀ j>tap k, x j=frame zero t j
def Test (x : Row) (k : Nat) := Quiet x (tap k) (span k)

variable {x : Row} {t k m : Nat}

theorem Sealed.nonempty (a : Sealed x t) (p : ¬Empty x t k) (le : t≤stage k*m) :
    Disrupt (frame zero (stage k*m)) (frame x (stage k*m-t)) (tap k) (span k) := by
  have ne : x≠frame zero t := fun e => p (fun j _ => congrFun e j)
  obtain ⟨j,g⟩ := exists_rightmost ne a
  have l : tap k<j := Int.lt_of_not_ge (fun h => p (fun i u => g.2 i (by omega)))
  have u : j≤ -8 := Int.le_of_not_gt (fun z => g.1 (a j z))
  exact transmit g l u le

theorem Sealed.test (a : Sealed x t) (le : t≤stage k*m) :
    Test (frame x (stage k*m-t)) k ↔ Empty x t k := by
  constructor
  · intro q
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,l,u⟩ := (a.nonempty bad le).fire
    exact Bool.false_ne_true ((q _ l).symm.trans u)
  intro e
  have copy := Ruler.same (a:=tap k+1) (fun j l => e j (by omega)) (stage k*m-t)
  rw [←Ruler.add,Nat.add_sub_of_le le] at copy
  apply blank.mp
  intro j lo hi
  exact (copy _ (by omega)).trans (blankAt _ _ _ lo hi)

theorem Test.hold : Test x k ↔ ∀ s≤span k, frame x s (tap k)=x (tap k) := quiet

/-- Every lower cell can carry independently chosen data. The
reading tests the entire interval of length −8−tap k. The
receiver's own initial state and the material below it are free. -/
theorem stored (a : ∀ j> -8, x j=zero j) (k m : Nat) :
    Test (frame x (stage k*m)) k ↔ ∀ j, tap k<j → j≤ -8 → x j=false := by
  have h : Sealed x 0 := by rw [Sealed,Ruler.origin];exact a
  have z := h.test (k:=k) (m:=m) (Nat.zero_le _)
  rw [Nat.sub_zero,Empty,Ruler.origin] at z
  rw [z]
  constructor
  · intro b j l u
    rw [b j l,zero.edge.2 _ (by omega)]
  intro b j l
  by_cases u : j≤ -8
  · rw [b j l u,zero.edge.2 _ (by omega)]
  exact a j (by omega)

theorem width (n : Nat) : (n:Int)≤ -8-tap n := by
  have := rays.upper n
  have := (tap.bounds 0).2
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
