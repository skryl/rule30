import Rule30.LampStopOctaveRankCheck

/-!
The western nineteen sites wait through an unbounded number of
68-tick periods. A complete clock cycle is 256 such periods.
-/
namespace Rule30.LampStop.Octave.Rank
open HiddenTile (Strip tick tick_bit)
open HiddenFollow.Phase (eff)
open Half (clock)
open Half.Band (Layer Idle)
open Ruler (frame)

def edge (t : Nat) := eff (state t)

theorem effective {n z : Nat} (b : z<2^n) (q : Fin 4) :
    tick (2^n*q.val+z)%2^n=tick (2^n*eff q.val+z)%2^n := by
  have e : q.val.testBit 0=(eff q.val).testBit 0 ∧
      (q.val.testBit 0 || q.val.testBit 1)=
      ((eff q.val).testBit 0 || (eff q.val).testBit 1) :=
    (by decide : ∀q : Fin 4,q.val.testBit 0=(eff q.val).testBit 0 ∧
      (q.val.testBit 0 || q.val.testBit 1)=
      ((eff q.val).testBit 0 || (eff q.val).testBit 1)) q
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases a : i<n
  · simp only [a,decide_true,Bool.true_and,tick_bit,Nat.testBit_two_pow_mul_add _ b,localRule]
    by_cases f : i+2<n
    · simp [f,show i+1<n by omega]
    by_cases g : i+1<n
    · simp [f,g,show i+2-n=0 by omega,e.1]
    simp only [if_true,if_neg f,if_neg g,show i+1-n=0 by omega,show i+2-n=1 by omega,e.2]
  simp [a]

private theorem lap (k : Nat) : Layer clock 19 (bank k) 68=bank (k+1) := by
  have e := blocks ⟨k%256,by omega⟩
  dsimp only [bank] at e
  rw [Nat.mod_mod,show (k%256+1)%256=(k+1)%256 by omega] at e
  exact e

private theorem bound (t : Nat) : state t<2^19 := by
  unfold state
  cases t%68 with
  | zero => rw [Layer,bank];exact Nat.mod_lt _ (by decide)
  | succ i => rw [Layer];exact Nat.mod_lt _ (by decide)

theorem stable (t : Nat) : state t<2^19 ∧ eff (state t)=edge t ∧
    ∀q : Fin 4,eff q.val=clock t → tick (2^19*q.val+state t)%2^19=state (t+1) := by
  refine ⟨bound t,rfl,?_⟩
  intro q e
  rw [effective (bound t) q,e,show clock t=clock (t%68) by simp [clock],state,←Layer,state]
  by_cases h : t%68=67
  · rw [h,show (t+1)%68=0 by omega,show (t+1)/68=t/68+1 by omega]
    exact lap (t/68)
  rw [show (t+1)/68=t/68 by omega,show (t+1)%68=t%68+1 by omega]

theorem installed {x : Row} {a b : Bool} {m : Nat}
    (z : Strip x (-19) 19 seed)
    (h : Idle clock x 0 (146+68*m)) (p : m%256=slots a b%256) :
    Strip (frame x (146+68*m)) (-19) 19 (header a b) := by
  have w : Strip x (0-↑(19:Nat)) 19 (state 0) := z
  have g := (Half.Band.idle (by decide) stable w h).1
  have e : state (146+68*m)=state (146+68*slots a b) := by
    unfold state bank
    rw [show (146+68*m)/68%256=(146+68*slots a b)/68%256 by omega,
      show (146+68*m)%68=(146+68*slots a b)%68 by omega]
  rw [e,indexed] at g
  exact g

end Rule30.LampStop.Octave.Rank
