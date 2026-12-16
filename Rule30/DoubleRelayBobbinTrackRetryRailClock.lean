import Rule30.DoubleRelayBobbinTrackRetrySparseFlight

/-! A predetermined observer moves east at speed one except for
single-tick holds at a geometric sequence of times. It has one
physical trajectory for every input, independent of all retries. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open Rotor.Front.Pair.Compass
open Sparse (largest)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p

def unit (k : Nat) := (Q).P*2^k
def count (k : Nat) := 2^((largest p+1)*k)
def block (k : Nat) := unit p k*count p k
def edge (k r : Nat) := unit p k*(count p k+r)
def tick (k r : Nat) := edge p k r+k

theorem unit_pos (k : Nat) : 0<unit p k := Nat.mul_pos ((Q).e.positive _) (Nat.two_pow_pos _)

theorem count_ge (k : Nat) : 2^k≤count p k :=
  Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem clock (k : Nat) : block p k=(Q).P*2^((largest p+2)*k) := by
  rw [block,unit,count,Nat.mul_assoc,←Nat.pow_add,
    show (largest p+2)*k=k+(largest p+1)*k by rw [Nat.succ_mul];omega]

theorem ratio (k : Nat) : block p (k+1)=block p k*2^(largest p+2) := by
  rw [clock,clock,Nat.mul_succ,Nat.pow_add,Nat.mul_assoc]

theorem positive (k : Nat) : k<block p k :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_trans (count_ge p k) (Nat.le_mul_of_pos_left _ (unit_pos p k)))

theorem grows (k : Nat) : 4*block p k≤block p (k+1) := by
  rw [ratio,Nat.mul_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 2≤largest p+2))

theorem increasing {k n : Nat} (h : k<n) : block p k<block p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := positive p n
    have b := grows p n
    by_cases v : k=n
    · subst k;omega
    have := ih (by omega)
    omega

theorem within (k : Nat) {r : Nat} (l : r≤count p k) :
    block p k≤edge p k r ∧ edge p k r≤tick p k r ∧ tick p k r<block p (k+1) := by
  have b := Nat.mul_le_mul_left (unit p k) l
  have a := positive p k
  have g := grows p k
  rw [tick,edge,Nat.mul_add]
  change unit p k*r≤block p k at b
  change block p k≤block p k+_ ∧ block p k+_≤block p k+_+k ∧ block p k+_+k<_
  omega

def lag : Nat → Nat
  | 0 => 0
  | t+1 => if block p (lag t+1)≤t+1 then lag t+1 else lag t

def site (t : Nat) := (↑t:Int)-↑(lag p t)

theorem bounded (t : Nat) :
    (lag p t=0 ∨ block p (lag p t)≤t) ∧ t<block p (lag p t+1) := by
  induction t with
  | zero => exact ⟨Or.inl rfl,Nat.lt_trans (by decide : 0<1) (positive p 1)⟩
  | succ t ih =>
    rw [lag]
    split
    next h =>
      have u : block p (lag p t+1)<block p (lag p t+1+1) := increasing p (by omega)
      exact ⟨Or.inr h,by omega⟩
    next h =>
      exact ⟨ih.1.imp_right (fun y => Nat.le_trans y (Nat.le_succ _)),by omega⟩

theorem at_block {k t : Nat} (l : block p k≤t) (h : t<block p (k+1)) : lag p t=k := by
  obtain ⟨a,b⟩ := bounded p t
  by_cases f : lag p t+1<k
  · have := increasing p f;omega
  by_cases z : k+1<lag p t
  · have := increasing p z;omega
  by_cases o : lag p t+1=k
  · rw [o] at b;omega
  by_cases v : k+1=lag p t
  · rw [v] at h;omega
  omega

theorem tracks (k : Nat) {r : Nat} (l : r≤count p k) :
    site p (tick p k r)=↑(edge p k r) := by
  obtain ⟨a,b,h⟩ := within p k l
  rw [site,at_block p (Nat.le_trans a b) h,tick];omega

theorem motion (t : Nat) :
    site p (t+1)=site p t ∨ site p (t+1)=site p t+1 := by
  rw [site,site,lag]
  split <;> omega

theorem holds (t : Nat) :
    site p (t+1)=site p t ↔ ∃k,t+1=block p (k+1) := by
  obtain ⟨a,b⟩ := bounded p t
  rw [site,site,lag]
  constructor
  · split
    · exact fun _ => ⟨lag p t,by omega⟩
    omega
  rintro ⟨k,h⟩
  have w : block p k<block p (k+1) := increasing p (by omega)
  have v := at_block p (k:=k) (t:=t) (by omega) (by omega)
  rw [v,if_pos (by omega)];omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
