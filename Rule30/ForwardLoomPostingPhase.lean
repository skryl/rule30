import Rule30.ForwardLoomPosting

/-! Calibrate the common reference at the first launch carrying
the newly written token. The tap is its future head address. -/
namespace Rule30.SparseTag.Posting
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (seed elapsed)
open Select (address slot gap)

variable (d : Nat) (xs : Line)

def targetRank := launch (3*ready d xs) (live xs)
def age := targetRank d xs-launch 0 (Select.raw (d+1) xs true)
def adjust := (seed program).align (address (d+1) xs+1)
  (targetRank d xs) (gap (d+1)) (2^(address (d+1) xs-42*slot (d+1)-3)) true
def shift := adjust d xs+gap (d+1)
def basis := Focus.age (seed program) (shift d xs)
def bias := Focus.sense (basis d xs) (address (d+1) xs)

theorem ageEq : age d xs=elapsed program (Select.raw (d+1) xs true) (ready d xs) := by
  rw [elapsed,posted];rfl

theorem arrival :
    launch 0 (Select.raw (d+1) xs true)+age d xs=launch (3*ready d xs) (live xs) := by
  have g := (Focus.Path.reaches (p:=program) (w:=Select.raw (d+1) xs true) (k:=ready d xs)
    (fun j l => (smaller d xs true).live j (by omega))).2
  rw [posted] at g
  rw [ageEq]
  exact g

theorem both :
    let c := seed program
    let p := c.tap (address (d+1) xs+1)
    c.row (adjust d xs+targetRank d xs) p=false ∧
    c.row (shift d xs+targetRank d xs) p=true := by
  have e : 42*slot (d+1)+4+(address (d+1) xs-42*slot (d+1)-3)=address (d+1) xs+1 := by
    have := (Select.lower (d+1) xs).2.1;omega
  have h : gap (d+1)*2^(address (d+1) xs-42*slot (d+1)-3)=2^(address (d+1) xs+1)*262143 := by
    rw [gap,show 4194288=2^4*262143 by decide,←Nat.mul_assoc,←Nat.pow_add,
      Nat.mul_right_comm,←Nat.pow_add,e]
  exact (seed program).pair _ _ _ _ _ true h (by decide)

theorem phase (b : Bool) :
    let c := basis d xs
    let p := c.tap (address (d+1) xs+1)
    c.row (launch 0 (Select.raw (d+1) xs b)+age d xs) p=b := by
  have h := arrival d xs
  rw [Select.difference] at h
  dsimp only [basis]
  rw [Focus.aged,Focus.location]
  cases b
  · rw [show shift d xs+(launch 0 (Select.raw (d+1) xs false)+age d xs)=
      adjust d xs+(launch 0 (Select.raw (d+1) xs false)+gap (d+1)+age d xs)
        by unfold shift;omega,h]
    exact (both d xs).1
  rw [Select.difference,h]
  exact (both d xs).2

end Rule30.SparseTag.Posting
