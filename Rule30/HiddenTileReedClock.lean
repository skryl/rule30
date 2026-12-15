import Rule30.HiddenTileReedInstall
import Rule30.HiddenTileMastClock

/-! The western period supplies a changing tap at every dyadic
return. We inspect it far enough west that no assumption about
the finite data or the memory state is needed. -/
namespace Rule30.HiddenTile.Reed
open Mast (residue dyadic)
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry (input fuel)
open Ruler (frame)

theorem deep {x : Row} (w : West x 0) (t n : Nat) (l : t≤n) :
    run x t (-1-↑n)=west t n := by
  induction t generalizing n with
  | zero => exact w n
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [run,step,localRule,show (-1:Int)-↑(n+1)-1= -1-↑(n+1+1) by omega,
        show (-1:Int)-↑(n+1)+1= -1-↑n by omega,ih _ (by omega),ih _ (by omega),
        ih _ (by omega),back (n+1) _]
      change ((_ ^^ (west t (n+1) || west t n)) ^^ (west t (n+1) || west t n))=_
      simp

def cell (n : Nat) := (jump anchor n).1

theorem tail (t n : Nat) : west t (24220+n)=(cell (n%728)).testBit (index t) := by
  rw [west,←wrapped,←joined,arrived]
  rfl

theorem phase {z : Nat} (h : z>>>14=z%2^4225) (i : Nat) (l : i<4239) :
    z.testBit i=z.testBit (i%14) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases g : i<14
    · rw [Nat.mod_eq_of_lt g]
    have v := congrArg (fun q : Nat => q.testBit (i-14)) h
    simp only [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : i-14<4225),Bool.true_and] at v
    rw [show 14+(i-14)=i by omega] at v
    rw [v,ih (i-14) (by omega) (by omega),show (i-14)%14=i%14 by omega]

def pick (r : Nat) : Nat := if r=64 ∨ r=128 ∨ r=184 then 9 else 2

theorem stable (t r : Nat) :
    (cell (pick r)).testBit (index t)=(cell (pick r)).testBit (t%14) := by
  have g : (cell (pick r))>>>14=cell (pick r)%2^4225 := by
    unfold pick
    split <;> decide +kernel
  rw [phase g _ (by unfold index;split <;> omega),
    show index t%14=t%14 by unfold index;split <;> omega]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem select : ∀ i : Fin 14,
    (cell (pick (residue i))).testBit (residue i%14)≠
    (cell ((pick (residue i)+residue i)%728)).testBit 0 := by
  decide +kernel

def depth (t : Nat) := 24220+(pick (t%728)+728*t)
def inspect (t : Nat) : Int := -1-↑(depth t)-↑t

theorem changed {x : Row} (h : West x 0) (j : Nat) :
    let t := 2*2^j
    frame x t (inspect t)≠x (inspect t) := by
  let t := 2*2^j
  change frame x t (inspect t)≠x (inspect t)
  obtain ⟨i,u⟩ := dyadic j
  change t%728=residue i at u
  have g : t≤depth t := by unfold depth;omega
  rw [frame,show inspect t+↑t= -1-↑(depth t) by unfold inspect;omega,
      deep h t _ g,show inspect t= -1-↑(depth t+t) by unfold inspect;omega,h]
  have r : pick (residue i)<728 := by unfold pick;split <;> decide
  rw [depth,u,Nat.add_assoc 24220,tail,tail,
      show (pick (residue i)+728*t)%728=pick (residue i) by omega,stable,
      show t%14=residue i%14 by omega,
      show (pick (residue i)+728*t+t)%728=(pick (residue i)+residue i)%728 by omega]
  exact select i

variable (a b : Bool)

theorem upper : Fast.Top (start a b) 45 (fuel a b) := by
  intro i
  rw [start,row,if_neg (by omega),show ((45:Int)+↑i).toNat=45+i by omega,
    ←Nat.testBit_shiftRight]
  rw [show seed a b>>>45=fuel a b by cases a <;> cases b <;> decide]

def launchClock : Fast.Clock where
  x := start a b
  P := 2
  d := 80
  E := launch 0 (input a b)
  H := (upper a b).returns (k:=35) (by cases a <;> cases b <;> decide)
  B j := (80-inspect (2*2^j)).toNat
  L j := by
    have e : inspect (2*2^j)≤0 := by unfold inspect;omega
    rw [show 80-↑(80-inspect (2*2^j)).toNat=inspect (2*2^j) by omega]
    exact changed (row.western _) _

end Rule30.HiddenTile.Reed
