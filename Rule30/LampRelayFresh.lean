import Rule30.LampRelayAlarm

/-!
Every low transfer after the first boundary compares a genuinely
changed three-cell operand. This includes a transfer immediately
after a disabled round. Restoring any changed site by itself removes
the alarm and advances the next instruction by eight ticks.
-/
namespace Rule30.Quick.LampRelay

open LampNand (transferOf)
open LampLoop (Fresh pair restored alter)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

variable {x : Nat}

private theorem inactive (a : x.testBit 0=false) (b : x.testBit 1=false)
    (c : x.testBit 2=false) (d : x.testBit 3=false) (e : x.testBit 4=true) :
    transferOf false (Quick.next x)=false := by
  have table : ∀ i : Fin 256,
      transferOf false (Quick.next (16+32*i.val))=false := by decide +kernel
  let y := x%2^13
  have h : Agree x y 13 := Agree.truncate x 13
  have w : y%2^5=16 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases l : i<5
    · rw [decide_eq_true l,Bool.true_and,←h _ (by omega)]
      match i with
      | 0 => exact a
      | 1 => exact b
      | 2 => exact c
      | 3 => exact d
      | 4 => exact e
      | _+5 => omega
    rw [decide_eq_false l,Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 16<2^5)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  have v : Agree (Quick.next x) (Quick.next y) 5 := h.sweep
  have z : y<8192 := Nat.mod_lt _ (by decide)
  have f := table ⟨y/32,by omega⟩
  dsimp only at f
  rw [show 16+32*(y/32)=y by omega] at f
  unfold transferOf transfer enable augend addend at f ⊢
  rw [v 0 (by decide),v 2 (by decide),v 3 (by decide),v 4 (by decide),f]

theorem fresh (h : Ready x) (d : transferOf false (Quick.next x)=true) :
    Fresh (row x) (run (row x) 8) := by
  rw [h.pass]
  constructor
  · obtain ⟨r,_,b,c,e⟩ := pair h.next d
    by_cases l : x.testBit 2=false
    · by_cases m : x.testBit 3=false
      · by_cases n : x.testBit 4=true
        · cases q : x.testBit 0
          · have z := inactive q (h.1.trans q) l m n
            exact Bool.noConfusion (z.symm.trans d)
          have u := h.update
          unfold enable operand at u
          rw [q,l,m,n,r] at u
          contradiction
        exact ⟨5,by decide,by decide,fun y => n (y.trans e)⟩
      exact ⟨4,by decide,by decide,fun y => m (y.trans c)⟩
    exact ⟨3,by decide,by decide,fun y => l (y.trans b)⟩
  intro i l r neq
  obtain ⟨p,q⟩ := restored h.next d i l r
  refine ⟨?_,p,q,q.fast⟩
  rw [alter,if_pos rfl]
  cases f : row x i <;> cases g : row (Quick.next x) i <;> simp_all

end Rule30.Quick.LampRelay
