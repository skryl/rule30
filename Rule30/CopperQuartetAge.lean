import Rule30.CopperQuartetSignal

/-! The ordinary board can be mounted with an odd dilation. A single common phase shift makes each earlier raw command literal again. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

/-- Bijective binary, used to retime the ordinary high-trigger board. -/
def digits : Nat → Nat → Word
  | 0,_=>[]
  | k+1,n=>if n=0 then [] else decide (n%2=0)::digits k ((n-1)/2)

theorem decoded (k n : Nat) (l : n≤k) : body (digits k n)=n := by
  induction k generalizing n with
  | zero => rw [show n=0 by omega];rfl
  | succ k ih =>
    rw [digits]
    split
    · subst n;rfl
    rw [body,ih _ (by omega)]
    by_cases a : n%2=0 <;> simp [a,Bool.toNat] <;> omega

def synthetic (e : Nat) := digits e ((e-5)/2)

theorem decodedAge (e : Nat) (a : 5≤e) (b : e%2=1) : age 0 (synthetic e)=e := by
  rw [age,synthetic,decoded _ _ (by omega),Nat.pow_zero,Nat.one_mul]
  omega

variable (c : Clock) (d a : Nat)

def tune : Nat → Nat
  | 0 => 0
  | k+1 =>
    let u := tune k
    if c.row (a+u+d*2^k) (c.tap (k+1)) then u else u+2^(k+1)

theorem even (m : Nat) : tune c d a m%2=0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tune]
    split
    · exact ih
    rw [Nat.pow_succ]
    omega

theorem tuned (m k : Nat) (h : k<m) :
    c.row (a+tune c d a m+d*2^k) (c.tap (k+1))=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tune]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · split
      · assumption
      rename_i g
      rw [←Nat.add_assoc,Nat.add_right_comm,Bool.eq_not_of_ne (c.front _ _).1,
        Bool.eq_false_iff.mpr g]
      rfl
    split
    · exact ih l
    rw [←Nat.add_assoc,Nat.add_right_comm,(c.front _ _).2 _ (c.decreasing (Nat.succ_lt_succ l)),ih l]

theorem polarized (m k : Nat) (o : d%2=1) (h : k<m) (b : Bool) (w : Word) :
    c.row (a+tune c d a m+d*age k (b::w)) (c.tap (k+1))=b := by
  rw [GuardMarch.phase,Nat.mul_add,←Nat.add_assoc,
    Nat.mul_left_comm d (2^(k+1)),c.stride,tuned _ _ _ _ _ h,Nat.mul_mod,o]
  cases b <;> simp [Bool.toNat] <;> omega

def shift (q : Socket) (rate : Nat) := tune q.clock rate q.bias (q.command+1)
def adapter (q : Socket) (rate : Nat) (u : Word) := synthetic (shift q rate+rate*age 0 u)

theorem entry (q : Socket) (o : d%2=1) (u : Word) :
    q.entry (adapter q d u)=q.bias+shift q d+d*age 0 u := by
  have z : shift q d%2=0 := even _ _ _ _
  have p : 5≤d*age 0 u := Nat.le_trans
    (show 5≤age 0 u by simp [age]) (Nat.le_mul_of_pos_left _ (by omega))
  have e : d*age 0 u%2=1 := by
    rw [Nat.mul_mod,o]
    simp [age]
  rw [Socket.entry,adapter,decodedAge _ (by omega) (by omega),Nat.add_assoc]

end Rule30.Copper.Quartet
