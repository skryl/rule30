import Rule30.WatchHeadCanalSpeedRate

/-! Lower thresholds for longer marked queues. For any strict
subunit rational speed, a sufficiently long tape suffices. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
open Fast (Clock)
open Compass.Pulse (Word)
variable {e : Encoding} {c : Clock} {w v : Word} {p : Plan.Target}
  {a b d k u : Nat} {r : Int}

def floor : Nat → Nat
  | 0 => 0
  | m+1 => 4+8*floor m
def low (m : Nat) := 7+8*floor m
def Allowed (a b m : Nat) := 4*b<(b-a)*low m

theorem minimum {m : Nat} (l : m≤v.length) : floor m≤body v := by
  induction m generalizing v with
  | zero => simp [floor]
  | succ m ih =>
    cases v with
    | nil => simp at l
    | cons h t =>
      have q := ih (v:=t) (Nat.le_of_succ_le_succ l)
      rw [body,floor];omega

theorem attained (m : Nat) :
    body (true::List.replicate m false)+1=low m := by
  have q : body (List.replicate m false)=floor m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,body,ih,floor];rfl
  rw [body,q,low];simp;omega

theorem fits {m : Nat} (z : v.head?=some true) (l : m<v.length)
    (h : Allowed a b m) : Fits a b v := by
  cases v with
  | nil => contradiction
  | cons x t =>
    have q := minimum (v:=t) (m:=m) (Nat.le_of_succ_le_succ l)
    apply Nat.lt_of_lt_of_le h
    apply Nat.mul_le_mul_left
    rw [body,show x=true from Option.some.inj z,low]
    simp
    omega


theorem growth (m : Nat) : 4*8^m+3≤low m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ,low,floor];unfold low at ih;omega

theorem longEnough {m : Nat} (v : a<b) (l : b≤8^m) : Allowed a b m := by
  have h := Nat.le_mul_of_pos_left (low m) (show 0<b-a by omega)
  have u := growth m
  unfold Allowed;omega

theorem anyRate (v : a<b) : ∃ m,Allowed a b m := by
  have f : b<2^b := Nat.lt_two_pow_self
  exact ⟨b,longEnough v (Nat.le_trans (Nat.le_of_lt f)
    (Nat.pow_le_pow_left (by decide : 2≤8) b))⟩

theorem singleton : Allowed a b 0 ↔ 7*a<3*b := by
  unfold Allowed
  rw [show low 0=7 by decide];omega

theorem pair : Allowed a b 1 ↔ 39*a<35*b := by
  unfold Allowed
  rw [show low 1=39 by decide];omega

theorem triple : Allowed a b 2 ↔ 295*a<291*b := by
  unfold Allowed
  rw [show low 2=295 by decide];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
