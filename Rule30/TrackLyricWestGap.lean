import Rule30.DoubleRelayBobbinTrackLatchFixed
import Rule30.TrackNeedleLength

/-! One-sided separation of the canonical singleton age. Above a
candidate at rank n, no other Queue launch can lie in the next 8^n
strobes. Below the candidate the physical left edge will reject it. -/
namespace Rule30.TrackLyric.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 800

def seed := Weave.input [false]
def target (n : Nat) := 8^n*9586983
def scale (k : Nat) (v : Word) := 8^k*(Queue.body v+1)
def rank (q : Nat) := (q.log2-23)/3
def band (q n : Nat) := 8^n*9586982≤q ∧ q<target n

theorem start (n : Nat) : scale n seed=target n := rfl

theorem launch (k : Nat) (v : Word) : Queue.launch (3*k) v=scale k v := by
  rw [Queue.formula,Nat.pow_mul];rfl

theorem size (v : Word) : Queue.body v+1≤8^v.length := by
  have u := Queue.bounded v
  rw [Nat.pow_mul] at u
  exact u

theorem range (k : Nat) (v : Word) : 8^(k+v.length)<2*scale k v := by
  have h := (TrackNeedle.full (3*k) v).1
  rw [Queue.limit,←Nat.mul_add,Nat.pow_mul,launch] at h
  exact h

variable {k n q : Nat} {v w : Word}

theorem gap (n k : Nat) (v : Word) :
    target n<scale k v → target n+8^n≤scale k v := by
  induction n generalizing k v with
  | zero => simp only [Nat.pow_zero];omega
  | succ n ih =>
    have a : target (n+1)=8*target n := by rw [target,target,Nat.pow_succ',Nat.mul_assoc]
    rw [a,Nat.pow_succ']
    cases k with
    | succ k =>
      have h : scale (k+1) v=8*scale k v := by rw [scale,scale,Nat.pow_succ',Nat.mul_assoc]
      rw [h]
      intro g
      have := ih k v (by omega)
      omega
    | zero =>
      cases v with
      | nil =>
        change 8*target n<1 → _
        have p := Nat.pow_pos (n:=n) (by decide : 0<8)
        unfold target
        omega
      | cons b v =>
        have r : b.toNat≤1 := by cases b <;> decide
        simp only [scale,Nat.pow_zero,Nat.one_mul,Queue.body]
        intro g
        have z := ih 0 v (by simp only [scale,Nat.pow_zero,Nat.one_mul];omega)
        rw [scale,Nat.pow_zero,Nat.one_mul,target] at z
        have := Queue.twice v
        unfold target at g ⊢
        omega

theorem recover (h : Queue.body v=Queue.body w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w => rw [Queue.body,Queue.body] at h;omega
  | cons b v ih =>
    cases w with
    | nil => rw [Queue.body,Queue.body] at h;omega
    | cons c w =>
      rw [Queue.body,Queue.body] at h
      cases b <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] at h
      all_goals first | omega | rw [ih (w:=w) (by omega)]

theorem identify (e : scale k v=target n) :
    k=n ∧ v=seed := by
  rw [←start,←launch,←launch,Queue.launch,Queue.launch] at e
  have h := Nat.succ.inj e
  have eq := Queue.selected (3*k) v
  rw [h,←Queue.selected] at eq
  have d : k=n := by omega
  subst k
  refine ⟨rfl,recover ?_⟩
  have a : scale n v=scale n seed := by rw [←launch,←launch,Queue.launch,Queue.launch,h]
  have b := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=n) (by decide : 0<8)) a
  exact Nat.succ.inj b

theorem decoded (h : band q n) : rank q=n := by
  rw [band,target,show 8^n=2^(3*n) by rw [Nat.pow_mul]] at h
  have p := Nat.two_pow_pos (3*n)
  have e : q≠0 := by omega
  have a : 3*n+23≤q.log2 :=
    (Nat.le_log2 e).mpr (by rw [Nat.pow_add,show 2^23=8388608 by decide];omega)
  have b : q.log2<3*n+24 :=
    (Nat.log2_lt e).mpr (by rw [Nat.pow_add,show 2^24=16777216 by decide];omega)
  unfold rank
  omega

theorem inside (e : q+(Queue.body w+1)=target n) (l : w.length≤n) :
    band q n := by
  have h := Nat.le_trans (size w) (Nat.pow_le_pow_right (by decide : 0<8) l)
  unfold band target
  unfold target at e
  omega

end Rule30.TrackLyric.West
