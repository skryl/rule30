import Rule30.CompassQueueFlareGrowthRun

/-! Identify the generation boundaries explicitly. Each is a
genuine Queue launch, with the whole current tape in its parse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open CTS (next)
open Prefix (alarm)

def groups (d i : Nat) := 2^(d-i)*3^i
def generationTape (d i : Nat) := tape (decide (0<i)) (groups d i) true
def boundary (d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => boundary d i+4*(groups d i+1)

theorem sizes (d i : Nat) :
    (generationTape d i).length=4*(groups d i+1) := by
  rw [generationTape,length]
  omega

theorem counted (d i : Nat) (l : i≤d) :
    boundary d i+4*visits (d-i) (3^i)=4*visits d 1 := by
  induction i with
  | zero => simp [boundary]
  | succ i ih =>
    have z := ih (by omega)
    rw [show d-i=d-(i+1)+1 by omega,visits,Nat.mul_add,
      show 3*3^i=3^(i+1) from Nat.pow_succ'.symm,
      show 2^(d-(i+1)+1)*3^i=groups d i by unfold groups;rw [show d-i=d-(i+1)+1 by omega]] at z
    rw [boundary,Nat.add_assoc,z]

theorem completed (d : Nat) : boundary d (d+1)=4*visits d 1 := by
  have e := counted d d (Nat.le_refl _)
  rw [Nat.sub_self,visits] at e
  rw [boundary,groups,Nat.sub_self,Nat.pow_zero,Nat.one_mul,e]

theorem descendants (d i : Nat) (l : i<d) :
    Route (generationTape d i) (generationTape d i).length (begin (generationTape d (i+1))) := by
  rw [sizes,generationTape,generationTape]
  have g := generation (decide (0<i)) (groups d i) true
  have a : 3*groups d i=2*groups d (i+1) := by
    rw [groups,groups,show d-i=d-(i+1)+1 by omega,Nat.pow_succ' (n:=d-(i+1)),
      show 3^(i+1)=3*3^i from Nat.pow_succ',Nat.mul_assoc 2,
      Nat.mul_left_comm 3 2,Nat.mul_left_comm 3 (2^(d-(i+1)))]
  rw [a,twin] at g
  rw [decide_eq_true (by omega : 0<i+1)]
  exact g

theorem reachedGeneration (d i : Nat) (l : i≤d) :
    Route (input d true) (boundary d i) (begin (generationTape d i)) := by
  induction i with
  | zero =>
    simp [Route,atStep,Focus.Path.state,iterateSource,input,generationTape,groups,boundary,begin]
  | succ i ih =>
    have g := (ih (by omega)).then (descendants d i l)
    rwa [boundary,←sizes]

theorem nextGeneration (d : Nat) :
    Route (input d true) (boundary d (d+1)) (begin (pairs (active d)++flag true)) := by
  rw [completed]
  exact generated d

theorem before (d i : Nat) (l : i≤d) : boundary d i<steps d := by
  have z := counted d i l
  unfold steps rounds
  omega

theorem advances (d i : Nat) (l : i≤d) :
    let c := clock d true
    let u := boundary d i
    let n := age d true u
    let v := generationTape d i
    let t := stamp d true u
    boundary d (i+1)=u+v.length ∧
    t<time d true ∧ c.State (begin v) n ∧ c.parse (c.row n) (3*u) v=true ∧
    ¬alarm.fires (run (code.row (input d true)) t) ∧
    ¬Key.event (run (code.row (input d true)) t) := by
  obtain ⟨a,h,_⟩ := command d true (boundary d i) (fun _ => before d i l)
  have z := strict d true (boundary d i) (steps d) (by simp) (before d i l)
  rw [timing] at z
  rw [(reachedGeneration d i l).1] at a h
  dsimp only
  exact ⟨by rw [boundary,sizes],z,a,h,guard _ _ _ z⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
