import Rule30.BeatReachBand

namespace Rule30.Coupler.Beat.Reach
open Center.Reverse (word short)
open Center.Masks (repeatBlock repeat_bit full full_bit pre pre_step)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 262144
set_option Elab.async false

variable {z : Row} {a : Int} {j t k n : Nat}

set_option maxHeartbeats 130000

theorem forced (h : Ready z a) (g : Through z a 9) :
    word (run z 15) (a+2) 16 % 4096=0xba2 := by
  obtain ⟨s,l,q⟩ := walk (t:=0) (m:=64) h g (by decide)
    (by rw [blocked,full_bit,decide_eq_true (short ..)])
  unfold bad at q
  split at q
  · rename_i e
    let r := s/8
    have d : r<9 := by unfold r;omega
    have u : run z s (a+2)=false := by
      rw [show s=8*r by unfold r;omega,
        ready h (k:=r) (fun j l=>g j (by omega)) _ (by omega),show a+2-a=2 by omega]
      decide +kernel
    have v : run z s (a+2+1)=true := by
      rw [show a+2+1=a+3 by omega,show s=8*r by unfold r;omega]
      exact high g d
    have m : word (run z s) (a+2) 16 % 4 = 2 := by
      rw [word,u,word,v,show false.toNat=0 by rfl,show true.toNat=1 by rfl];omega
    rw [repeat_bit,m,Bool.and_eq_true] at q
    exact False.elim ((by decide : (11:Nat).testBit 2≠true) q.2)
  split at q
  · rename_i e
    subst s
    rw [repeat_bit,Bool.and_eq_true,Nat.testBit_two_pow] at q
    exact (of_decide_eq_true q.2).symm
  simp at q

theorem align (h : Ready z a) (g : Through z a 9) (i : Int) (l : i≤a+13) :
    run z 15 i=bit (i-(a+10)) := by
  by_cases c : i≤a+1
  · rw [left h g (by decide) i c, clock]
    exact same (by omega)
  have q : ∀j : Fin 12,(0xba2:Nat).testBit j.val=bit (↑j.val-8) := by decide +kernel
  let j : Fin 12 := ⟨(i-(a+2)).toNat,by omega⟩
  have e : (j.val:Int)=i-(a+2) := by unfold j;simp;omega
  have u := q j
  rw [←forced h g,show (4096:Nat)=2^12 by decide,Nat.testBit_mod_two_pow,
    decide_eq_true j.isLt,Bool.true_and,Center.word_bit _ _ (by omega),
    show a+2+↑j.val=i by omega,show (j.val:Int)-8=i-(a+10) by omega] at u
  exact u

theorem aligned (h : Ready z a) (g : Through z a 9) :
    Ready (run z 15) (a+10) :=
  fun i l=>align h g i (by omega)

theorem pass (h : Ready z a) (g : Through z a (8+n)) :
    Through (run z 15) (a+10) n := by
  intro j l v
  have q := align (ready h (k:=j) (fun i d=>g i (by omega))) (by
    intro i d f
    apply g (j+i) (by omega)
    rw [Low,Nat.mul_add,run_add];exact f)
    (a+10+3) (by omega)
  rw [←run_add,Nat.add_comm,run_add,
    show a+10+3-(a+10)=3 by omega] at q
  rw [Low,q] at v
  exact (by decide +kernel : bit 3≠false) v

end Rule30.Coupler.Beat.Reach
