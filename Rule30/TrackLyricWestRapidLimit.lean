import Rule30.TrackLyricWestRapidSchedule

/-! The exact survey needs n bits of state in the worst case on
length n+1 words beginning with one. An unrestricted monitor may
inspect other dates or avoid this schedule entirely. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1300

def reader (p : CTS.Program) (domain : Word → Prop) : Scheduler p domain Mark where
  state w := register p (trace p w)
  tick c _ := c
  asks c t := decide (hit p c.q t (shift c.live) ∨ hit p c.q t (shift c.live+1))
  follows _ _ _ := decide_eq_true_iff
  silent w _ t h := by
    simp only [decide_eq_false_iff_not] at h
    rw [register,update,if_neg (fun e => h (.inr e)),if_neg (fun e => h (.inl e))]

def digits : Nat → Nat → Word
  | 0,_ => []
  | n+1,x => decide (x%2=1)::digits n (x/2)

theorem sizeDigits (n x : Nat) : (digits n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

theorem oneToOne {n x y : Nat} (x1 : x<2^n) (y1 : y<2^n) (e : digits n x=digits n y) :
    x=y := by
  induction n generalizing x y with
  | zero => rw [Nat.pow_zero] at x1 y1;omega
  | succ n ih =>
    rw [Nat.pow_succ] at x1 y1
    rw [digits,digits,List.cons.injEq] at e
    have z := ih (x:=x/2) (y:=y/2) (by omega) (by omega) e.2
    have v : x%2=1 ↔ y%2=1 := by rw [←decide_eq_true_iff (p:=x%2=1),e.1,decide_eq_true_eq]
    omega

variable {p : CTS.Program} {domain : Word → Prop} {N : Nat}

theorem capacityNeeded (S : Scheduler p domain (Fin N)) (n : Nat)
    (a : ∀w : Word,w.length=n → domain (true::w)) : 2^n≤N := by
  apply Nat.le_of_not_gt
  intro u
  let f := fun i => (S.state (true::digits n i) (cut p n)).val
  obtain ⟨i,j,g,l,e⟩ := Cascade.duplicate N f (fun i => (S.state _ _).isLt)
  have b := identifies S (a _ (sizeDigits n i)) (a _ (sizeDigits n j))
    (by rw [List.length_cons,sizeDigits]) (by rw [List.length_cons,sizeDigits]) (Fin.ext e)
  have d := oneToOne (n:=n) (x:=i) (y:=j) (by omega) (by omega) (List.cons.inj b).2
  omega

theorem noFinite (p : CTS.Program) (N : Nat) (domain : Word → Prop)
    (a : ∀w,domain (true::w)) : ¬Nonempty (Scheduler p domain (Fin N)) := by
  rintro ⟨s⟩
  exact Nat.not_lt_of_le (capacityNeeded s N (fun w _ => a w)) Nat.lt_two_pow_self

theorem timeBound (p : CTS.Program) (n : Nat) : cut p n<2097152*period p*period p*512^n := by
  have l : 8^n+1≤2*8^n := by have := Nat.pow_pos (n:=n) (by decide : 0<8);omega
  apply Nat.lt_of_lt_of_le (cubic (Slots.wide p (8^n)) (by decide : 0<8))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 3))
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm n 3,Nat.pow_mul,
    show (8:Nat)^3=512 by rfl,show (2097152:Nat)=262144*2^3 by rfl]
  exact Nat.le_of_eq (by ac_rfl)

end Rule30.TrackLyric.West.Rapid
