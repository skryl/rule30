import Rule30.DoubleRelayBobbinTrackLatchAlignment

/-! The initial queue weight cancels the difference of the two
returning queue weights modulo any prescribed period. This works
at the original clock rate, keeping the very first timestamp. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur
open TrackClock (starts)
set_option Elab.async false

def elapsed (u : Word) (t : Nat) :=
  (Walker.hands source u.length ((Queue.code source).row u) t).elapsed

theorem ledger (u : Word) (t : Nat) (h : line source u t≠[]) :
    elapsed u t+(Queue.body u+1)=2^(3*t)*(Queue.body (line source u t)+1) := by
  have f := (Walker.follows source u t h).1
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.add_comm] at f
  exact f

variable {p d h : Nat}

theorem arriving (t : Nat) (m : 2^(3*t)%p=power d%p) :
    (2^(3*t)*(Queue.body (answer true).tape+1))%p =
      (2^(3*t)*(Queue.body (answer false).tape+1)+14*(correction%p)*power d)%p := by
  rw [answer_weight,Nat.add_right_comm (Queue.body _) _ 1,Nat.mul_add]
  apply plus rfl
  rw [Nat.mul_comm]
  exact times (times rfl (Nat.mod_mod _ _).symm) m

def dates (h d k : Nat) (b : Bool) := starts source (board h d k b)
def sampleAt (h d k K : Nat) (b : Bool) (i : Nat) := dates h d k b (K*i)

theorem synchronized (u : Stable p d) (l : d*(correction%p+1)<2^h)
    (y : 920∣200*(2^h-1)+280) (t : Nat)
    (z : 920∣t) (r : 200*(2^h-1)+280≤t) (m : 2^(3*t)%p=power d%p) :
    dates h d (correction%p) true t%p=dates h d (correction%p) false t%p := by
  let B := board h d (correction%p)
  let f := 14*(correction%p)*power d
  have a (b : Bool) : elapsed (B b) t+(Queue.body (B b)+1)=
      2^(3*t)*(Queue.body (answer b).tape+1) := by
    rw [ledger _ _ (nonempty u.pos l b t),aligned u.pos l b t y z r]
  have b : (Queue.body (B true)+1)%p=(Queue.body (B false)+1+f)%p := by
    rw [Nat.add_right_comm _ 1]
    exact plus (pair_add u l) rfl
  have c : (elapsed (B true) t+(Queue.body (B true)+1))%p =
      (elapsed (B false) t+(Queue.body (B false)+1+f))%p := by
    rw [a,←Nat.add_assoc,a]
    exact arriving t m
  exact times rfl (cancel c b)

theorem original (h d k : Nat) (b : Bool) : dates h d k b 0=0 := by
  change (Queue.panel source).P*0=0
  exact Nat.mul_zero _

theorem choose_stride (u : Stable p d) (limit : Nat) :
    ∃K,limit<K ∧ ∀i, 920 ∣ K*(i+1) ∧ 2^(3*(K*(i+1)))%p=power d%p := by
  let x := (limit+1)*d
  have g := Nat.le_mul_of_pos_right (limit+1) u.pos
  refine ⟨920*x,by unfold x;omega,?_⟩
  intro i
  refine ⟨Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _,?_⟩
  let v := 115*(limit+1)*(i+1)
  have a : 0<v := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have b : 3*(920*x*(i+1))=24*(d*v) := by
    unfold x v
    rw [Nat.mul_comm (limit+1) d]
    simp only [←Nat.mul_assoc]
    rw [show 24*d*115=3*920*d by omega]
  rw [b]
  exact (show power (d*v)%p=power d%p by
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
    rw [e]
    exact u.block j)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
