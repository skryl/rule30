import Rule30.TwoRenewalHead

/-!
Arithmetic meaning of acceptance. The auxiliary identity uses only
nonnegative multiples, so each witness is literally a reload count.
There is no Chinese-remainder calculation in either installer.
-/
namespace Rule30.Two.Renewal
open Feedback.Five.Latch.Once (pulse)

theorem difference (p q : Nat) (hp : 0<p) (hq : 0<q) :
    ∃ i j, Nat.gcd p q+q*j=p*i := by
  by_cases b : p=q
  · subst p
    exact ⟨1,0,by simp⟩
  rcases Nat.lt_or_gt_of_ne b with l|l
  · obtain ⟨i,j,e⟩ := difference p (q-p) hp (by omega)
    have a : (q-p)*j+p*j=q*j := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    rw [Nat.gcd_sub_self_right (by omega)] at e
    exact ⟨i+j,j,by rw [Nat.mul_add];omega⟩
  obtain ⟨i,j,e⟩ := difference (p-q) q (by omega) hq
  have a : (p-q)*i+q*i=p*i := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [Nat.gcd_sub_self_left (by omega)] at e
  exact ⟨i,j+i,by rw [Nat.mul_add];omega⟩
termination_by p+q
decreasing_by all_goals omega

theorem compatible (a b x y : Nat) (h : x≤y) :
    (∃ i, Joint (due a x) (due b y) i) ↔ Nat.gcd (a+1) (b+1) ∣ y-x := by
  simp only [Joint,marks]
  constructor
  · rintro ⟨i,⟨_,s⟩,⟨l,t⟩⟩
    rw [show y-x=(i-x)-(i-y) by omega]
    exact Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left _ _) s)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) t)
  rintro ⟨k,e⟩
  obtain ⟨i,j,l⟩ := difference (a+1) (b+1) (by omega) (by omega)
  have c := congrArg (fun z => z*k) l
  dsimp only at c
  rw [Nat.add_mul,←e,Nat.mul_assoc (b+1),Nat.mul_assoc (a+1)] at c
  refine ⟨x+(a+1)*(i*k),⟨by omega,i*k,by omega⟩,by omega,j*k,by omega⟩

def gap (x y : Nat) := (x-y)+(y-x)

theorem arithmetic (a b x y : Nat) :
    Halts (step Source.table) (stopped Source.table) (Source.start a b x y) ↔
      Nat.gcd (a+1) (b+1) ∣ gap x y := by
  rw [Source.halts]
  have e : (∃ n, First (due a x) (due b y) n) ↔
      ∃ n, Joint (due a x) (due b y) n := by
    refine ⟨fun ⟨n,h⟩ => ⟨n,h.1⟩,?_⟩
    rintro ⟨n,h⟩
    obtain ⟨k,_,s⟩ := earliest h
    exact ⟨k,s⟩
  rw [e]
  rcases Nat.le_total x y with h|h
  · rw [compatible _ _ _ _ h, gap, Nat.sub_eq_zero_of_le h,Nat.zero_add]
  rw [gap,Nat.sub_eq_zero_of_le h,Nat.add_zero (x-y),Nat.gcd_comm,←compatible _ _ _ _ h]
  exact exists_congr fun _ => and_comm

theorem number_test (a b x y t : Nat) :
    Feedback.Five.detector.fires (run ((station a b x y).row []) t) ↔
      t=date (horizon a b x y) ∧ Nat.gcd (a+1) (b+1) ∣ gap x y := by
  rw [fixed_site,arithmetic]

theorem coprimality (a b t : Nat) :
    Feedback.Five.detector.fires (run ((station a b a 0).row []) t) ↔
      t=date ((a+1)*(b+1)) ∧ Nat.gcd (a+1) (b+1)=1 := by
  simp only [number_test,horizon,budget,Nat.sub_self,Nat.zero_sub,Nat.zero_max,
    Nat.zero_add,gap,Nat.sub_zero,Nat.add_zero]
  refine and_congr_right fun _ => ⟨fun d => ?_,fun e => by rw [e];exact Nat.one_dvd _⟩
  apply Nat.eq_one_of_dvd_one
  have h := Nat.dvd_sub (Nat.gcd_dvd_left (a+1) (b+1)) d
  rwa [show a+1-a=1 by omega] at h

theorem inverse (a b t : Nat) :
    pulse ((moving a b a 0).row []) t ↔
      ∃ i, t=52*i+26 ∧ a+1 ∣ i+1 ∧ b+1 ∣ i ∧
        ∀ j, j<i → ¬(a+1 ∣ j+1 ∧ b+1 ∣ j) := by
  simp only [report,First,Joint,marks,cyclic,Nat.zero_le,true_and,Nat.sub_zero,and_assoc]

end Rule30.Two.Renewal
