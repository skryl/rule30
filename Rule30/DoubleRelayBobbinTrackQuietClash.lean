import Rule30.DoubleRelayBobbinTrackQuietLead
import Rule30.FixedQueue

/-! A bit sent along a Quiet ray collides with the reference pair.
The ordinary four-cell collision word is 1001 or 1010. Flipping the
first cell at launch gives the two westbound Steer entrance words. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Clash
open TrackBeacon (pair)
open FixedQueue (tick unpack unpack_tick)
set_option Elab.async false

def front : Nat → Nat
  | 0 => 3
  | n+1 => FixedQueue.tick (front n)

private theorem physical (n : Nat) : run pair n=unpack (1+n) (front n) := by
  induction n with
  | zero =>
    funext i
    rw [run,pair,front,unpack]
    by_cases h : i= -1 ∨ i=0
    · rcases h with rfl|rfl <;> decide
    rw [decide_eq_false h]
    split
    next g =>
      have v : 2≤(i+↑(1+0:Nat)).toNat := by omega
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3<2^2)
        (Nat.pow_le_pow_right (by decide) v))).symm
    rfl
  | succ n ih =>
    rw [run,ih,front,show 1+(n+1)=1+n+1 by omega,unpack_tick]

theorem cell (n i : Nat) :
    run pair n (-1-↑n+↑i)=(front n).testBit i := by
  rw [physical,unpack,if_pos (by omega),show (-1-↑n+↑i+↑(1+n:Nat) : Int).toNat=i by omega]

private theorem step_mod {x y : Nat} (h : x%2^22=y%2^22) :
    FixedQueue.tick x%2^22=FixedQueue.tick y%2^22 := by
  have g (m : Nat) : (x<<<m)%2^22=(y<<<m)%2^22 := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,←Nat.mod_mul_mod,h,Nat.mod_mul_mod]
  rw [FixedQueue.tick,FixedQueue.tick,Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,
    Nat.or_mod_two_pow,Nat.or_mod_two_pow,g,g,h]

theorem stable (n : Nat) : front (24+n+4)%2^22=front (24+n)%2^22 := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact step_mod ih

def extra (r : Nat) := [3,5,7,2,7,11,8,4][r]!
def entrance (d : Nat) : Nat := if d=6 ∨ d%8=4 ∨ (d%8=5 ∧ d≠13) then 4 else 8
def wait (d : Nat) : Nat :=
  if d<22 then [0,0,0,2,0,0,12,4,7,9,12,6,11,23,12,8,11,13,15,10,15,22][d]!
  else 4*(d/8)+extra (d%8)

theorem codes (d : Nat) : entrance d=4 ∨ entrance d=8 := by
  unfold entrance
  split <;> simp

private theorem grid : ∀r : Fin 8,
    r.val≤2*extra r.val ∧ 2*extra r.val-r.val+4≤22 ∧
    ∀j : Fin 4,(front (24+extra r.val)%2^22).testBit (2*extra r.val-r.val+j.val)=
      (if r.val=4 ∨ r.val=5 then 5 else 9 : Nat).testBit j.val := by decide +kernel

private theorem few : ∀d : Fin 48,6≤d.val → d.val≤2*wait d.val ∧
    ∀j : Fin 4,(front (wait d.val)).testBit (2*wait d.val-d.val+j.val)=
      (entrance d.val+1).testBit j.val := by decide +kernel

theorem collision (d : Nat) (u : 6≤d) : d≤2*wait d ∧
    ∀j : Fin 4,(front (wait d)).testBit (2*wait d-d+j.val)=(entrance d+1).testBit j.val := by
  by_cases l : d<48
  · exact few ⟨d,l⟩ u
  let r := d%8
  have z := grid ⟨r,by unfold r;omega⟩
  dsimp only at z
  rw [wait,if_neg (by omega)]
  have count : d=8*(d/8)+r := by unfold r;omega
  have back (n : Nat) :
      front (24+extra r+4*n)%2^22=front (24+extra r)%2^22 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,show 24+extra r+4*n=24+(extra r+4*n) by omega,stable]
      rwa [←Nat.add_assoc]
  have same : front (4*(d/8)+extra (d%8))%2^22=front (24+extra r)%2^22 := by
    rw [show 4*(d/8)+extra (d%8)=24+extra r+4*(d/8-6) by change 4*(d/8)+extra r=_;omega]
    exact back _
  change d≤2*(4*(d/8)+extra r) ∧ ∀j : Fin 4,
    (front (4*(d/8)+extra r)).testBit (2*(4*(d/8)+extra r)-d+j.val)=(entrance d+1).testBit j.val
  refine ⟨by omega,fun j => ?_⟩
  have v := z.2.2 j
  rw [←same,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and] at v
  rw [show 2*(4*(d/8)+extra r)-d=2*extra r-r by omega]
  have q : entrance d+1=(if r=4 ∨ r=5 then 5 else 9) := by
    unfold entrance r
    split <;> split <;> omega
  rw [q]
  exact v

theorem clean (d : Nat) (u : 6≤d) (j : Nat) (l : j<4) :
    run pair (wait d) (-1-↑d+↑(wait d)+↑j)=(entrance d+1).testBit j := by
  have q := collision d u
  rw [show -1-↑d+↑(wait d)+↑j= -1-↑(wait d)+↑(2*wait d-d+j:Nat) by omega,cell]
  exact q.2 ⟨j,l⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Clash
