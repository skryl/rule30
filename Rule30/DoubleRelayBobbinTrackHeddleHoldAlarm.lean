import Rule30.DoubleRelayBobbinTrackHeddleHold

/-! A four-sample stationary alarm. The first high register is
sufficient to start a permanent train of returns. The entire history
before any chosen edit is part of the comparison, including the seam. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Hold
open Center.Reverse (word)
set_option Elab.async false

def seed (east : Row) (v : Bool) : Row :=
  install fun i => if i<36 then (0xbef0997a+4*v.toNat : Nat).testBit i.toNat else east i

theorem sole (east : Row) (v : Bool) (i : Int) :
    seed east v i=if i=2 then v else seed east false i := by
  by_cases l : 2≤i ∧ i<36
  · have d : ∀j : Fin 36,∀u : Bool,
        (0xbef0997a+4*u.toNat : Nat).testBit j.val=
          if j.val=2 then u else (0xbef0997a : Nat).testBit j.val := by decide +kernel
    have g := d ⟨i.toNat,by omega⟩ v
    simp only [seed,install,if_neg (by omega : ¬i< -3),if_neg (by omega : ¬i<2),
      if_pos l.2,show i.toNat=2 ↔ i=2 by omega] at g ⊢
    exact g
  rw [if_neg (by omega)]
  by_cases z : i<2
  · simp [seed,install,z]
  simp [seed,install,z,show ¬i<36 by omega]

theorem loaded (east : Row) (b : Bool) : Safe (seed east b) b := by
  cases b
  · refine ⟨armed _,?_⟩
    have e : word (seed east false) 0 36=0xbef0997a := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases l : i<36
      · rw [Center.word_bit _ _ l,Int.zero_add]
        by_cases a : i<2
        · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
        rw [seed,install,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
        rfl
      have s := Nat.pow_le_pow_right (by decide : 0<2) (show 36≤i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) s),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xbef0997a < 2^36) s)]
    rw [show width false=36 by rfl,e]
    decide
  exact high (armed _) rfl rfl rfl

def hit (v : Nat → Bool) (t : Nat) :=
  v t=true ∧ v (t+1)=false ∧ v (t+2)=true ∧ v (t+3)=true

private instance (v : Nat → Bool) (t : Nat) : Decidable (hit v t) := by
  unfold hit;infer_instance

private theorem pattern (b : Bool) (t : Nat) :
    hit (out b) t ↔ b=true ∧ t%11=0 := by
  have u : ∀v : Bool,∀i : Fin 11,hit (out v) i.val ↔ v=true ∧ i.val=0 := by
    decide +kernel
  have e := u b ⟨t%11,by omega⟩
  simpa only [hit,out,Nat.mod_mod,Nat.mod_add_mod] using e

variable {x : Row} {b : Bool}

theorem Safe.alarm (h : Safe x b) (t : Nat) :
    hit (sample x) t ↔ b=true ∧ t%11=0 := by
  rw [show sample x=out b from funext h.trace]
  exact pattern b t

def raise (x : Row) (n : Nat) :=
  splice x (set (run x (11*n)) true) n

theorem Safe.changed (h : Safe x false) (n t : Nat) :
    raise x n t=out (decide (11*n≤t)) t := by
  rw [raise,splice]
  split
  · next e => rw [h.trace,decide_eq_false (by omega : ¬11*n≤t)]
  next e =>
    rw [(h.write n).trace,decide_eq_true (by omega : 11*n≤t),out,out,
      show (t-11*n)%11=t%11 by omega]

/-- Scanning one tick at a time across the edit gives no early
reports. Exactly the later rounds carry the four-tick word. -/
theorem Safe.train (h : Safe x false) (n t : Nat) :
    hit (raise x n) t ↔ 11*n≤t ∧ t%11=0 := by
  rw [hit,h.changed,h.changed,h.changed,h.changed]
  by_cases l : 11*n≤t
  · rw [decide_eq_true l,decide_eq_true (by omega : 11*n≤t+1),
      decide_eq_true (by omega : 11*n≤t+2),decide_eq_true (by omega : 11*n≤t+3)]
    simpa only [l,true_and] using pattern true t
  by_cases u : t+3<11*n
  · rw [decide_eq_false l,decide_eq_false (by omega : ¬11*n≤t+1),
      decide_eq_false (by omega : ¬11*n≤t+2),decide_eq_false (by omega : ¬11*n≤t+3)]
    simpa only [l,Bool.false_eq_true,false_and] using pattern false t
  rw [decide_eq_false l,decide_eq_true (by omega : 11*n≤t+3)]
  simp only [l,false_and,out]
  rcases (show t+3=11*n ∨ t+2=11*n ∨ t+1=11*n by omega) with a|a|a
  · rw [decide_eq_false (by omega : ¬11*n≤t+1),show (t+1)%11=9 by omega]
    simp [show (968:Nat).testBit 9=true by decide]
  · rw [show (t+3)%11=1 by omega]
    simp [show (1021:Nat).testBit 1=false by decide]
  rw [show t%11=10 by omega]
  simp [show (968:Nat).testBit 10=false by decide]

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Hold
