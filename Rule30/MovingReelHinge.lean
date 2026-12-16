import Rule30.MovingReelClaspInjective

/-!
The first command writes a one-bit choice of next instruction.
The second command uses that very cell to admit or reject a
challenge. No junction state is supplied separately.
-/
namespace Rule30.MovingReel.Hinge
open Ballot (Code seed Marked Pins)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)

def high (i : Nat) : Code := List.replicate i (some true)
def left (i : Nat) : Code := high i++[none]
def right (j : Nat) : Code := high j++[some false]
def both (i j : Nat) := left i++right j
def build (i j : Nat) (u : Code) := seed (both i j++u)
def carry (i j : Nat) (u : Code) := run (build i j u) (143*i)
def input (i j : Nat) (u : Code) := run (build i j u) (143*(i+1))

variable (i j : Nat) (u : Code)

theorem arm (g : 0<i) : Marked (carry i j u) (seed (none::(right j++u))) := by
  have e : Clasp.First (high i) 0 true := by
    obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt g)
    rw [h];exact ⟨_,rfl⟩
  rw [carry,build,both,left,List.append_assoc,List.append_assoc,List.singleton_append]
  have b := e.pass (none::(right j++u))
  rw [high,List.length_replicate] at b
  exact b

theorem armed (g : 0<i) : Marked (input i j u) (seed (right j++u)) := by
  rw [input,Nat.mul_succ,run_add]
  exact (arm i j u g).next.1

theorem cold : input 0 j u=seed (right j++u) := Ballot.blank (Ballot.clear _)

theorem rest (v : Code) : seed v 9=false := by
  rw [Ballot.clear _ _ (by decide),Gauge.base,
    Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.periodic]
  decide +kernel

theorem handoff :
    carry i j u 9=decide (0<i) ∧ Pins (carry i j u) none ∧
    input i j u 9=carry i j u 9 ∧ Low (input i j u) (seed (right j++u)) := by
  by_cases g : 0<i
  · have h := arm i j u g
    have s := armed i j u g
    exact ⟨h.marker.trans (decide_eq_true g).symm,h.read,s.marker.trans h.marker.symm,s.1⟩
  rw [show i=0 by omega,cold]
  rw [show carry 0 j u=seed (none::(right j++u)) from rfl]
  have h := rest (none::(right j++u))
  exact ⟨h,Ballot.read none (seed (right j++u)),(rest (right j++u)).trans h.symm,fun _ _=>rfl⟩

theorem low :
    let x := input i 0 u
    x 9=decide (0<i) ∧ Pins x (some false) ∧ Low x (Ballot.probe (seed u)) ∧
    Gauge.heard x 163 (i=0) := by
  dsimp only
  have h := handoff i 0 u
  refine ⟨h.2.2.1.trans h.1,?_,h.2.2.2,?_⟩
  · by_cases g : 0<i
    · exact Ballot.Marked.read (b:=some false) (armed i 0 u g)
    rw [show i=0 by omega,cold]
    exact Ballot.read (some false) (seed u)
  constructor
  · intro e;rw [e,cold];exact Ballot.wins (seed u)
  intro e;exact (armed i 0 u (by omega)).quiet

theorem chosen :
    Clasp.First (both i j) (if i=0 then 1 else 0) (decide (0<i+j)) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact ⟨[],rfl⟩
    | succ j =>
      rw [decide_eq_true (by omega : 0<0+(j+1))]
      exact ⟨_,rfl⟩
  | succ i =>
    rw [decide_eq_true (by omega : 0<i+1+j)]
    exact ⟨_,rfl⟩

theorem signal : Gauge.heard (build i j u) (143*(if i=0 then 1 else 0)+163) (i=0 ∧ j=0) := by
  have e : decide (0<i+j)=false ↔ i=0 ∧ j=0 := by simp
  rw [←e]
  exact ((chosen i j).report u).2.2

theorem delivered (a : 0<i+j) :
    Marked (run (build i j u) (143*(i+j+2))) (seed u) := by
  have h := chosen i j
  rw [decide_eq_true a] at h
  have l : (both i j).length=i+j+2 := by simp [both,left,right,high];omega
  rw [←l]
  exact h.pass _

end Rule30.MovingReel.Hinge
