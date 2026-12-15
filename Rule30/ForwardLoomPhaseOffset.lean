import Rule30.ForwardLoomPhaseCount

/-! The encoded label is congruent to the edge displacement
minus the ordinary age of its raw reference band. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (seed)
open ForwardLoom.Duel (Layout)
open Duel (address raw)

def key (N m : Nat) := 36+143*distance N m+(seed program).distance (address N+1)
def total (N : Nat) := ticks N+(seed program).P*(shift N+ForwardLoom.Weights.inputBase N+gap)
def rate (m n : Nat) (b : Bool) :=
  (seed program).P*(shift (Duel.size m n)+launch 0 (raw m n b))

variable (m n : Nat) (b : Bool)

theorem offset : (plan m n).offset=↑(ticks (Duel.size m n))-↑(key (Duel.size m n) m) := by
  rw [Layout.offset,ForwardLoom.Duel.shift,ForwardLoom.Duel.origin,
    ForwardLoom.Duel.location,Clock.tap,show (seed program).d=0 from rfl]
  rw [show (plan m n).address=address (Duel.size m n) from rfl,
      show (plan m n).east=distance (Duel.size m n) m from rfl,
      show (plan m n).ticks=ticks (Duel.size m n) from rfl]
  unfold key
  omega

theorem timing :
    rate m n b+2*(bump m+lead b)+ticks (Duel.size m n)=total (Duel.size m n) := by
  have h := ForwardLoom.Weights.initial m n b
  have g := leadingRank b
  rw [rate,total,show (seed program).P=2^28 from rfl,Nat.mul_add 2,middleRank]
  omega

private theorem combine (N m : Nat) :
    ForwardLoom.History.tag N (bias N) m+total N=key N m+2^(address N)*total N := by
  have h : (2^(address N)-1)*total N+total N=2^(address N)*total N := by
    conv => lhs; rhs; rw [←Nat.one_mul (total N)]
    rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.two_pow_pos _)]
  have e : bias N=36+143*Duel.arm N 0+(seed program).distance (address N+1)+
      (2^(address N)-1)*total N := rfl
  rw [ForwardLoom.History.tag,key,distance,
    show ForwardLoom.History.index N (bias N) m=scale N m from rfl]
  generalize scale N m=u
  rw [e]
  unfold Duel.arm
  omega

theorem balance : label (Duel.size m n) m b+rate m n b+ticks (Duel.size m n)=
    key (Duel.size m n) m+2^(address (Duel.size m n))*total (Duel.size m n) := by
  have a := timing m n b
  rw [←combine,label]
  omega

end Rule30.SparseTag.Tuned
