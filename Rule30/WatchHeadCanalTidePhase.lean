import Rule30.WatchHeadCanalTideSource

/-! Neutral leading frames multiply the rank gap by a power
of two. The reference alignment is a function of the two
lengths alone. Even the negative tap has a parse certificate. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed seed)

def entry (xs : Bits) (n : Nat) (b : Bool) := launch 0 (raw xs n b)
def rank (p n : Nat) := launch (address p n) (Ratio.payload n)
def age (xs : Bits) (n : Nat) := rank xs.length n-entry xs n true
def gap (p n : Nat) := 2^(42*p)*Ratio.gap n
def digit (p n : Nat) := 42*p+84*(n+1)+4
def count (n : Nat) := 262143*(2^(42*(n+1))-1)
def stride (n : Nat) := 2^(Ratio.address n-84*(n+1)-3)
def shift (p n : Nat) :=
  (seed program).align (address p n+1) (rank p n) (gap p n) (stride n) false
def basis (p n : Nat) := Focus.age (seed program) (shift p n)

variable (xs : Bits) (p n : Nat) (b : Bool)

theorem lower : size p n≤index p n ∧ digit p n+6≤address p n := by
  have a := (Ratio.lower n).1
  unfold address index size digit
  unfold Ratio.size at *
  omega

theorem strideEq : gap p n*stride n=2^(address p n+1)*count n := by
  rw [gap,Nat.mul_assoc,stride,Ratio.stride,←Nat.mul_assoc,←Nat.pow_add,
    show 42*p+(Ratio.address n+1)=address p n+1 by unfold Ratio.address address index;omega]
  rfl

theorem factors : gap p n=2^(digit p n)*count n := by
  rw [gap,Ratio.gap,show 4194288=2^4*262143 from rfl,Nat.mul_assoc (2^4),
    ←Nat.mul_assoc (2^(42*p)),←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_add]
  rfl

theorem residue : count n%64=1 := by
  have a : 2^(42*(n+1))%64=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 6≤42*(n+1)))
  have g := Nat.two_pow_pos (42*(n+1))
  have h : (2^(42*(n+1))-1)%64=63 := by omega
  rw [count,Nat.mul_mod,h]

theorem odd : count n%2=1 := by have := residue n;omega

theorem difference : entry xs n false=entry xs n true+gap xs.length n := by
  have e := Ratio.difference n
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at e
  have f : Rotor.Front.Pair.Compass.Queue.body (Ratio.raw n false)=
      Rotor.Front.Pair.Compass.Queue.body (Ratio.raw n true)+Ratio.gap n := by omega
  rw [entry,entry,raw,raw,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    Rotor.Front.Pair.Compass.Queue.append,Rotor.Front.Pair.Compass.Queue.append,f,width,
    show 3*(14*xs.length)=42*xs.length by omega,Nat.mul_add,gap]
  omega

theorem ageEq : age xs n=elapsed program (raw xs n true) (index xs.length n) := by
  rw [elapsed,generated];rfl

theorem arrival : entry xs n true+age xs n=rank xs.length n := by
  have e := (Focus.Path.reaches (p:=program) (path xs n).live).2
  rw [generated] at e
  rw [ageEq];exact e

theorem phase :
    let q := basis xs.length n
    q.row (entry xs n b+age xs n) (q.tap (address xs.length n+1))=b := by
  have g := (seed program).pair _ (rank xs.length n) _ _ _ false
    (strideEq xs.length n) (odd n)
  dsimp only [basis]
  rw [Focus.aged,Focus.location]
  cases b
  · rw [difference,show shift xs.length n+(entry xs n true+gap xs.length n+age xs n)=
      shift xs.length n+gap xs.length n+(entry xs n true+age xs n) by omega,arrival]
    exact g.2
  rw [arrival]
  exact g.1

theorem noTape : Strike.Bad (digit xs.length n) (entry xs n false+age xs n) := by
  have d : 2^(digit xs.length n+6) ∣ rank xs.length n :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (lower xs.length n).2) (aligned _ _)
  refine ⟨1,.inl rfl,?_⟩
  rw [difference,Nat.add_right_comm,arrival,←Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd d,
    Nat.zero_add,factors,Nat.pow_add,Nat.mul_mod_mul_left,show 2^6=64 from rfl,residue]

end Rule30.SparseTag.Tide
