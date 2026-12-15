import Rule30.ForwardLoomStrikeSource

/-! The calibration gives a literal one at the high head tap
of every reference and zero on the other sensitive input. -/
namespace Rule30.SparseTag.Strike
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (seed)
open Select (gap slot)
open Offset (central)

variable (d l : Nat)

def adjust := (seed program).align (address d l+1) (rank d l) (gap d)
    (2^(address d l-42*slot d-3)) (beta l)
def shift := adjust d l+if beta l then gap d else 0
def basis := Focus.age (seed program) (shift d l)

theorem lower :
    Offset.size d l≤index d l ∧ 42*slot d+4≤address d l := by
  have h := Select.lower d (central l)
  rw [Offset.representative,Select.address,Select.index] at h
  unfold address index
  omega

theorem both :
    let c := seed program
    let p := c.tap (address d l+1)
    c.row (adjust d l+rank d l) p=(!beta l) ∧
    c.row (adjust d l+gap d+rank d l) p=beta l := by
  have e : 42*slot d+4+(address d l-42*slot d-3)=address d l+1 := by
    have := (lower d l).2;omega
  have h : gap d*2^(address d l-42*slot d-3)=2^(address d l+1)*262143 := by
    rw [gap,show 4194288=2^4*262143 by decide,←Nat.mul_assoc,←Nat.pow_add,
      Nat.mul_right_comm,←Nat.pow_add,e]
  exact (seed program).pair _ _ _ _ _ _ h (by decide)

private theorem choose (c : Clock) (u : Bool → Nat) (a z t g r : Nat) (k b : Bool)
    (h : u k+t=r) (l : u true=u false+g)
    (e : c.row (a+r) (c.tap z)=(!k) ∧ c.row (a+g+r) (c.tap z)=k) :
    let v := Focus.age c (a+if k then g else 0)
    v.row (u b+t) (v.tap z)=(b==k) := by
  dsimp only
  rw [Focus.aged,Focus.location]
  cases b <;> cases k <;> simp at h e ⊢
  all_goals first | rw [show a+(u false+t)=a+r by omega,e.1]
                  | rw [show a+(u true+t)=a+g+r by omega,e.2]
                  | rw [show a+g+(u false+t)=a+r by omega,e.1]
                  | rw [show a+g+(u true+t)=a+g+r by omega,e.2]
  all_goals simp

theorem phase (b : Bool) :
    let c := basis d l
    c.row (launch 0 (Select.raw d (central l) b)+age d l) (c.tap (address d l+1))=
      (b==beta l) :=
  choose (seed program) (fun a => launch 0 (Select.raw d (central l) a)) (adjust d l)
    (address d l+1) (age d l) (gap d) (rank d l) (beta l) b (arrival d l)
    (Select.difference d (central l)) (both d l)

theorem high (c : Clock) (a : Nat) (v : Bits) :
    c.row (launch a (true::v)) (c.tap (a+1))=Focus.sense c a := by
  have e : launch a (true::v)=2^a+2^(a+1)*(3+4*digit v) := by
    rw [Rotor.Front.Pair.Compass.Queue.formula,digit,Nat.pow_succ,Nat.mul_assoc,
      show 4+2*true.toNat+8*digit v+1=2*(3+4*digit v)+1 by simp;omega,Nat.mul_succ]
    omega
  rw [e,c.stride,show (3+4*digit v)%2=1 by omega,decide_eq_true rfl,Bool.xor_true]
  rfl

theorem sense : Focus.sense (basis d l) (address d l)=true := by
  have a := phase d l (beta l)
  dsimp only at a
  rw [←reference,arrival,show (beta l==beta l)=true from by simp] at a
  exact (high (basis d l) (address d l)
    ([false,false,false]++stream (beginLine (beta l)++main (Offset.last l)))).symm.trans a

end Rule30.SparseTag.Strike
