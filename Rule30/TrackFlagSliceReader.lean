import Rule30.TrackFlagSliceRaw

/-! The finite test takes exactly one list of consecutive bits,
oldest first, and starts cold every time. It has no argument for
time, location, the number of logarithms, or the input program. -/
namespace Rule30.TrackPairRead.Slice
open Cluster (logs)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1500000

def step (x : Solo.State p × Bool) (b : Bool) := Solo.transition x.1 b

def test (p : CTS.Program) (bits : List Bool) :=
  (bits.foldl step (Solo.initial p,false)).2

def block (f : Nat → Bool) (n : Nat) := (List.range n).map f

def suffix (m : Nat) (f : Nat → Bool) (t : Nat) :=
  block (fromTick f (beginAt m t)) (logs (m+1) t)

def answer (p : CTS.Program) (m : Nat) (f : Nat → Bool) (t : Nat) :=
  test p (suffix m f t)

theorem size (m : Nat) (f : Nat → Bool) (t : Nat) :
    (suffix m f t).length=logs (m+1) t := by simp [suffix,block]

theorem folded (p : CTS.Program) (f : Nat → Bool) (n : Nat) :
    ((block f n).foldl step (Solo.initial p,false)).1=Solo.state p f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,List.range_succ,List.map_append,List.foldl_append]
    change (Solo.transition ((block f n).foldl step (Solo.initial p,false)).1 (f n)).1=_
    rw [ih,Solo.state]

theorem tested (p : CTS.Program) (f : Nat → Bool) (n : Nat) :
    test p (block f (n+1))=Solo.hit p f n := by
  rw [test,block,List.range_succ,List.map_append,List.foldl_append]
  change (Solo.transition ((block f n).foldl step (Solo.initial p,false)).1 (f n)).2=_
  rw [folded,Solo.hit]

theorem replay (p : CTS.Program) (m : Nat) (f : Nat → Bool) (t : Nat) :
    answer p m f t=readAt p m f t := by
  have b := Cluster.half m t
  dsimp only [answer,suffix,readAt]
  cases h : logs (m+1) t with
  | zero =>
    have v : beginAt m t=t+1 := by rw [beginAt,h,Nat.sub_zero]
    rw [if_neg (by omega)];rfl
  | succ n =>
    have v : beginAt m t=t-n := by rw [beginAt,h];omega
    rw [tested,if_pos (by omega),show t-beginAt m t=n by omega]

theorem accessible {m r t : Nat} (l : Cluster.horizon m r≤t) : r≤beginAt m t := by
  unfold beginAt
  by_cases d : 2*r≤t
  · have := Cluster.half m t;omega
  have y : logs (m+1) t≤logs (m+1) r+1 := Cluster.increment m (Cluster.twice (by omega))
  unfold Cluster.horizon at l
  omega

theorem since {m r t : Nat} (l : Cluster.horizon m r≤t) (f : Nat → Bool) :
    suffix m f t=suffix m (fun i => fromTick f r (i-r)) t := by
  have b := accessible l
  have z : fromTick f (beginAt m t)=
      fromTick (fun i => fromTick f r (i-r)) (beginAt m t) := by
    funext i
    dsimp only [fromTick]
    rw [Nat.add_sub_of_le (by omega : r≤beginAt m t+i)]
  rw [suffix,suffix,z]

end Rule30.TrackPairRead.Slice
