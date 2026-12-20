import Rule30.LampStopBorrowToggleWritePair
import Rule30.LampStopBorrowToggleWriteCompare

/-!
The expanded pair encoding exposes every digit separately. Addition,
subtraction and the stationary comparison detector are exact for every
width. The continuation sees the final carry or borrow at the standard
interface without a restart.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Arithmetic.Pair
open Finite (install)
set_option Elab.async false
set_option maxHeartbeats 1100000

def serial (sub : Bool) : Nat → Nat → Nat → List Op
  | 0, _, _ => []
  | w+1, a, b => packet sub (a.testBit 0) (b.testBit 0) ++ serial sub w (a/2) (b/2)

def answer (x : Row) : Nat → Nat
  | 0 => 0
  | w+1 => (run x 576 (-19)).toNat + 2*answer (run x 1152) w

variable {x : Row} {v : List Op} {s sub : Bool} {w a b t : Nat}

@[simp] theorem size (sub : Bool) (w a b : Nat) : (serial sub w a b).length=4*w := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
    rw [serial,List.length_append,ih,show (packet sub _ _).length=4 from rfl]
    omega

theorem bound (x : Row) (w : Nat) : answer x w<2^w := by
  induction w generalizing x with
  | zero => simp [answer]
  | succ w ih =>
    have q := ih (run x 1152)
    rw [answer,Nat.pow_succ]
    cases run x 576 (-19) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem letter (sub a b s : Bool) :
    let d := (op sub (a,b)).apply s
    let z := a ^^ b ^^ s
    if sub then a.toNat+2*d.toNat=b.toNat+s.toNat+z.toNat
    else a.toNat+b.toNat+s.toNat=z.toNat+2*d.toNat := by
  cases sub <;> cases a <;> cases b <;> cases s <;> rfl

theorem number (h : Fits x (install (serial sub w a b ++ v) s))
    (p : a<2^w) (q : b<2^w) :
    ∃d, Fits (run x (1152*w)) (install v d) ∧
      if sub then a+2^w*d.toNat=b+s.toNat+answer x w
      else a+b+s.toNat=answer x w+2^w*d.toNat := by
  induction w generalizing a b x s with
  | zero =>
    refine ⟨s,h,?_⟩
    simp only [Nat.pow_zero,Nat.one_mul,answer] at *
    split <;> omega
  | succ w ih =>
    rw [serial,List.append_assoc] at h
    rw [Nat.pow_succ] at p q
    obtain ⟨d,k,z⟩ := ih (next h) (by omega) (by omega)
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    refine ⟨d,k,?_⟩
    have r := letter sub (a.testBit 0) (b.testBit 0) s
    simp only [Nat.toNat_testBit,Nat.pow_zero,Nat.div_one] at r
    rw [answer,(raw h).2.2.1,Nat.pow_succ,
      show 2^w*2*d.toNat=2*(2^w*d.toNat) by rw [Nat.mul_comm (2^w),Nat.mul_assoc]]
    split at r <;> rename_i u
    · rw [if_pos u] at z ⊢
      omega
    rw [if_neg u] at z ⊢
    omega

theorem finish (h : Fits x (install (serial sub w a b ++ v) s))
    (p : a<2^w) (q : b<2^w) :
    ∃d,Fits (run x (1152*w)) (install v d) ∧ (d=true ↔ flag sub w a b s) := by
  obtain ⟨d,u,m⟩ := number h p q
  have z := bound x w
  refine ⟨d,u,?_⟩
  cases sub <;> cases d <;> simp [flag] at m ⊢ <;> omega

theorem silent (h : Fits x (install (serial sub w a b ++ v) s)) (l : t<1152*w) :
    ¬Probe.detector.fires (run x t) := by
  induction w generalizing t a b x s with
  | zero => omega
  | succ w ih =>
    rw [serial,List.append_assoc] at h
    by_cases u : t<1152
    · exact quiet h u
    rw [show t=1152+(t-1152) by omega,run_add]
    exact ih (next h) (by omega)

theorem alarm (h : Fits x (install (serial sub w a b ++ [.read]) s))
    (p : a<2^w) (q : b<2^w) (t : Nat) :
    Probe.detector.fires (run x t) ↔ t=1152*w+96 ∧ flag sub w a b s := by
  by_cases z : t<1152*w
  · exact ⟨fun e => (silent h z e).elim,fun e => by omega⟩
  obtain ⟨d,u,f⟩ := finish h p q
  rw [show t=1152*w+(t-1152*w) by omega,run_add,Finite.exact_time u,←f]
  constructor
  · rintro ⟨n,l,r,_,m⟩
    have e : n=0 := by simp at l;omega
    subst n
    rw [Finite.raw u _ (by omega)] at m
    exact ⟨by omega,m⟩
  rintro ⟨r,m⟩
  exact ⟨0,by simp,by omega,rfl,by rw [Finite.raw u 0 (by omega)];exact m⟩

end Rule30.LampStop.Borrow.Toggle.Write.Arithmetic.Pair
