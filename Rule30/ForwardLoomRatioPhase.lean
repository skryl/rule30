import Rule30.ForwardLoomRatioGap

/-! A common reference for the entire input length. The copy
of the longer-left-arm tape is used on both inputs. -/
namespace Rule30.SparseTag.Ratio
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (state elapsed seed)

variable (n : Nat)

def rank := launch (address n) (payload n)
def age := rank n-launch 0 (raw n true)
def shift := (seed program).align (address n+1) (rank n) (gap n)
  (2^(address n-84*(n+1)-3)) false
def basis := Focus.age (seed program) (shift n)

theorem lower : size n≤index n ∧ 84*(n+1)+4≤address n := by
  unfold address index size
  omega

theorem ageEq : age n=elapsed program (raw n true) (index n) := by
  rw [elapsed,generated];rfl

theorem arrival : launch 0 (raw n true)+age n=launch (3*index n) (payload n) := by
  have e := (Focus.Path.reaches (p:=program) (path n).live).2
  rw [generated] at e
  rw [ageEq];exact e

theorem stride :
    gap n*2^(address n-84*(n+1)-3)=2^(address n+1)*(262143*(2^(42*(n+1))-1)) := by
  have u : 84*(n+1)+4+(address n-84*(n+1)-3)=address n+1 := by
    have := (lower n).2;omega
  rw [gap,show 4194288=2^4*262143 by decide,Nat.mul_assoc (2^4),
    ←Nat.mul_assoc (2^(84*(n+1))) (2^4),←Nat.pow_add,Nat.mul_right_comm,←Nat.pow_add,u]

private theorem odd (a : Nat) (p : 0<a) : (262143*(2^a-1))%2=1 := by
  have h : (2^a-1)%2=1 := by
    cases a with
    | zero => omega
    | succ a => rw [Nat.pow_succ];have := Nat.two_pow_pos a;omega
  rw [Nat.mul_mod,h]

theorem phase (b : Bool) :
    let c := basis n
    c.row (launch 0 (raw n b)+age n) (c.tap (address n+1))=b := by
  have o := odd (42*(n+1)) (by omega)
  have g := (seed program).pair _ (rank n) _ _ _ false (stride n) o
  have a : launch 0 (raw n true)+age n=rank n := arrival n
  dsimp only [basis]
  rw [Focus.aged,Focus.location]
  cases b
  · rw [difference,show shift n+(launch 0 (raw n true)+gap n+age n)=shift n+gap n+
      (launch 0 (raw n true)+age n) by omega,a]
    exact g.2
  rw [a]
  exact g.1

theorem sense : Focus.sense (basis n) (address n)=true := by
  have a := phase n true
  dsimp only at a
  rw [arrival] at a
  exact (Strike.high (basis n) (address n)
    ([false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
      Depth.group ((half n+1)/2)))).symm.trans a

end Rule30.SparseTag.Ratio
