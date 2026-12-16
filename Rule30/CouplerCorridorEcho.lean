import Rule30.CouplerCorridorWrite

/-! Every read of the generated tape recurs as a raw physical
cell. Exponentially many recurrences are still inside the interval
of guaranteed neutral growth. -/
namespace Rule30.Coupler.Corridor.Bobbin
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

def replayAt (u : Word) (i r : Nat) := q.P*(stamp u i+2^(3*i+2)*r)
def loc (u : Word) (i t : Nat) := origin u.length+probe i+↑t

variable (u : Word)

theorem replay (i : Nat) (b : i<third u) (r : Nat) :
    run (row u) (replayAt u i r) (loc u i (replayAt u i r))=sample u i := by
  have z : q.tap (limitRank u.length)≤probe i := by
    apply Int.le_of_lt
    apply q.decreasing
    have a := limit u
    unfold limitRank
    omega
  rw [sample,loc,replayAt,retained _ _ _ z,retained _ _ _ z,←Nat.add_assoc]
  exact q.periodic _ _ _ _ (q.decreasing (by omega : 3*i+1<3*i+2))

theorem distinct (i r s : Nat) (l : r<s) : replayAt u i r<replayAt u i s :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _)) _) positive

theorem early (i : Nat) (g : i<third u) (r : Nat) (l : r≤2^(15*u.length)) :
    replayAt u i r≤2*depth u.length := by
  have f := Nat.le_trans (schedule u i g).2.1 (Nat.le_trans (prior u _ g) (enough u))
  have z : 2^(3*i+2)*r≤2^(60*u.length+3) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ l)
    rw [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have a := limit u
    omega
  have j : q.P*(2^(3*i+2)*r)≤depth u.length := Nat.mul_le_mul_left _ z
  rw [replayAt,Nat.mul_add]
  omega

theorem echo (i r : Nat) (b : i<(printed u).length) :
    let j := finish u.length+i
    let t := replayAt u j r
    run (row u) t (loc u j t)=(printed u)[i]?.getD false ∧
    (r≤2^(15*u.length) → t≤2*depth u.length) :=
  have g : finish u.length+i<third u := by unfold third;omega
  ⟨(replay u _ g r).trans (head u i b),early u _ g r⟩

theorem far (i : Nat) (b : i<third u) (t : Nat) :
    splice (depth u.length)+↑t<loc u i t := by
  have a := limit u
  have g : q.tap (limitRank u.length)<probe i := q.decreasing
    (by unfold limitRank;omega)
  unfold loc origin
  omega

end Rule30.Coupler.Corridor.Bobbin
