import Rule30.DoubleRelayBobbinTrackRetryRailClock

/-! The observer's one actual column at each tick can repeat the
whole signal on each intercepted ray. As one special case, it
replays the original column zero in order with arbitrary repetitions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p

def record (x : Row) : Column := fun t => run x t (site p t)

def Replay (p : CTS.Program) (r : Nat → Nat) := ∀k,r k≤count p k

def extract (r : Nat → Nat) (C : Column) : Column := fun k => C (tick p k (r k))

theorem scale (k : Nat) : k<unit p k ∧ unit p k≤block p k := by
  have h : 0<(Q).P := (Q).e.positive _
  exact ⟨Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ h),
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)⟩

theorem phase_bounds {k r s : Nat} (a : r≤count p k) (b : s<unit p k) :
    block p k≤edge p k r+s ∧ edge p k r+s<block p (k+1) := by
  have u := (scale p k).2
  have f := grows p k
  have h := Nat.mul_le_mul_left (unit p k) a
  change unit p k*r≤block p k at h
  rw [edge,Nat.mul_add]
  change block p k≤block p k+_+_ ∧ block p k+_+_ < _
  omega

theorem advance {k r u s t : Nat} (a : r<u) (l : s<unit p k) :
    edge p k r+s<edge p k u+t := by
  have b := Nat.mul_le_mul_left (unit p k)
    (by omega : count p k+r+1≤count p k+u)
  rw [Nat.mul_succ] at b
  unfold edge
  omega

theorem moves_on {k i r u s t : Nat} (a : r≤count p k) (l : s<unit p k) (b : k<i) :
    edge p k r+s<edge p i u+t := by
  have z := (phase_bounds p a l).2
  have c : block p (k+1)≤block p i := by
    by_cases h : k+1=i
    · rw [h];exact Nat.le_refl _
    exact Nat.le_of_lt (increasing p (by omega))
  have d : block p i≤edge p i u :=
    Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  omega

theorem order {r : Nat → Nat} (h : Replay p r) {k i : Nat} (a : k<i) :
    tick p k (r k)<tick p i (r i) :=
  moves_on p (h k) (scale p k).1 a

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w

theorem period (k r s : Nat) :
    Ruler.frame X (edge p k r+s) (-↑k)=Ruler.frame X s (-↑k) := by
  rw [Ruler.add]
  apply Ruler.same (a:=-↑k) _ _ _ (Int.le_refl _)
  intro i h
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,edge,unit,Nat.mul_assoc, (Q).offset]
  exact (Q).periodic _ _ _ _ (Int.lt_of_lt_of_le (Queue.Diagonal.horizon p k) h)

theorem echo {k r s : Nat} (a : r≤count p k) (b : s<unit p k) :
    record p X (edge p k r+s)=Ruler.frame X s (-↑k) := by
  obtain ⟨l,h⟩ := phase_bounds p a b
  rw [record,site,at_block p l h,←period p w k r s,Ruler.frame,
    show ↑(edge p k r+s:Nat)-(↑k:Int)= -↑k+↑(edge p k r+s:Nat) by omega]

theorem repeated (k r : Nat) (a : r≤count p k) :
    record p X (tick p k r)=Sparse.trace 0 X k := by
  rw [tick,echo p w a (scale p k).1,Ruler.frame,Sparse.trace]
  congr 1;omega

theorem restored {r : Nat → Nat} (h : Replay p r) :
    extract p r (record p X)=Sparse.trace 0 X := by
  funext k
  exact repeated p w k (r k) (h k)

theorem heads {r : Nat → Nat} (h : Replay p r) (n : Nat) :
    Sparse.answer p 0 (extract p r (record p X)) n=(tape p w n).head? := by
  rw [restored p w h,Sparse.read_raw]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
