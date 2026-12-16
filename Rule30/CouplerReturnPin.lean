import Rule30.CouplerReturnPhase

/-! The two raw inputs differ in one Weave letter. The age
increment is always 14 times a power of two. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)
open Queue (Panel panel launch body install)

def age (w : Word) := launch 0 (Weave.input w)
def initialAge (q h : Nat) (b : Bool) := age (seed q h b)

theorem space (q h : Nat) : tap 0 h<length q h := by
  unfold tap length
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem parts (q h : Nat) (b : Bool) :
    seed q h b=List.replicate (tap 0 h) false++b::
      List.replicate (length q h-tap 0 h-1) false := by
  have v := space q h
  apply List.ext_getElem
  · rw [(choice ..).1,List.length_append,List.length_replicate,List.length_cons,
      List.length_replicate]
    omega
  intro i l u
  unfold seed at l ⊢
  rw [List.getElem_ofFn]
  by_cases y : i<tap 0 h
  · rw [List.getElem_append_left (by rw [List.length_replicate];omega),
      List.getElem_replicate,decide_eq_false (show i≠tap 0 h by omega),Bool.false_and]
  rw [List.getElem_append_right (by rw [List.length_replicate];omega)]
  by_cases z : i=tap 0 h
  · subst i
    simp
  rw [decide_eq_false z,Bool.false_and]
  have f (j : Nat) (w : Word) (g : j<(b::w).length) (m : 0<j) :
      (b::w)[j]=w[j-1]'(by rw [List.length_cons] at g;omega) := by
    cases j with
    | zero => omega
    | succ j => rfl
  rw [f _ _ _ (by rw [List.length_replicate];omega),List.getElem_replicate]

theorem increment (q h : Nat) :
    initialAge q h true=initialAge q h false+2^(24*tap 0 h)*14 := by
  have after (w : Word) : body (Weave.input (true::w))=body (Weave.input (false::w))+14 := by
    rw [Weave.input,Weave.input,List.flatMap_cons,List.flatMap_cons,Queue.append,Queue.append,
      show (Weave.letter true).length=8 by rfl,show (Weave.letter false).length=8 by rfl,
      show body (Weave.letter true)=body (Weave.letter false)+14 by decide +kernel]
    omega
  have before (u v : Word) : Weave.input (u++v)=Weave.input u++Weave.input v :=
    List.flatMap_append
  unfold initialAge age
  rw [parts,parts,Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    before,before,Queue.append,Queue.append,after,Nat.mul_add,Weave.length,
    List.length_replicate,show 3*(8*tap 0 h)=24*tap 0 h by omega]
  omega

theorem separation (q h : Nat) : initialAge q h false%33≠initialAge q h true%33 := by
  rw [increment]
  intro t
  have k : 2^(24*tap 0 h)*14%33=2^(24*tap 0 h)*0%33 := by
    have drop (x y : Nat) (a : x%33=(x+y)%33) : y%33=0 := by omega
    rw [Nat.mul_zero]
    exact drop _ _ t
  exact (by decide : 14%33≠0%33) (remove _ _ _ k)

end Rule30.Coupler.Return
