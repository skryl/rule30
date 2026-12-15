import Rule30.ForwardLoomSelectAge

/-! The raw gap has odd factor 262143. The reference phase
is shared by all equal-length words of the same spacing. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (seed)

variable (d : Nat) (xs : Line)

def sense := Focus.sense (seed program) (address d xs)
def adjust := (seed program).align (address d xs+1)
  (launch (address d xs) [true]) (gap d) (2^(address d xs-42*slot d-3)) (sense d xs)
def shift := adjust d xs+gap d
def basis := Focus.age (seed program) (shift d xs)

theorem both :
    let c := seed program
    let a := address d xs
    c.row (adjust d xs+launch a [true]) (c.tap (a+1))=(!sense d xs) ∧
    c.row (shift d xs+launch a [true]) (c.tap (a+1))=sense d xs := by
  have e : 42*slot d+4+(address d xs-42*slot d-3)=address d xs+1 := by
    have := (lower d xs).2.1;omega
  have h : gap d*2^(address d xs-42*slot d-3)=2^(address d xs+1)*262143 := by
    rw [gap,show 4194288=2^4*262143 by decide,←Nat.mul_assoc,←Nat.pow_add,
      Nat.mul_right_comm,←Nat.pow_add,e]
  exact (seed program).pair _ _ _ _ _ _ h (by decide)

theorem phase :
    let c := basis d xs
    let p := c.tap (address d xs+1)
    c.row (launch 0 (raw d xs false)+age d xs) p=(!sense d xs) ∧
    c.row (launch 0 (raw d xs true)+age d xs) p=sense d xs := by
  have h := arrival d xs
  rw [difference] at h
  let v := [false,false,false,false,false,false]++stream (rest xs)
  have level (k : Nat) :
      let c := seed program
      let a := address d xs
      c.row (k+launch a (payload xs true)) (c.tap (a+1))=
        c.row (k+launch a [true]) (c.tap (a+1)) := by
    have g : address d xs=Duel.address (base d xs+11) := by unfold address index Duel.address;omega
    rw [g,show payload xs true=true::v from rfl]
    exact Tuned.level _ k v
  dsimp only [basis]
  rw [difference,Focus.aged,Focus.aged,Focus.location,
    show shift d xs+(launch 0 (raw d xs false)+age d xs)=
      adjust d xs+(launch 0 (raw d xs false)+gap d+age d xs) by unfold shift;omega,h]
  have u := level (adjust d xs)
  have v := level (shift d xs)
  dsimp only at u v
  rw [u,v]
  exact both d xs

end Rule30.SparseTag.Select
