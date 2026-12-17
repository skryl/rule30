import Rule30.LampCourierFlight

/-!
Distinguish the two unedited histories from the copies used for
causal tests. The equalities here concern entire infinite rows.
-/
namespace Rule30.Quick.LampCourier
open LampHop (readyGo atBit keep)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

variable (a : Bool)

/-- Nothing farther east than site five is supplied initially. -/
theorem growth (t : Nat) : run (initial a) t (5+↑t)=true ∧
    ∀ j>5+(t:Int), run (initial a) t j=false := by
  induction t with
  | zero =>
    refine ⟨by cases a <;> rfl,?_⟩
    intro i l
    obtain ⟨k,e⟩ : ∃ k : Nat, i=1+↑k := ⟨(i-1).toNat,by omega⟩
    rw [run,initial,row,e,right]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show seed a<2^5 by cases a <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ n ih =>
    constructor
    · rw [run,step,show (5:Int)+↑(n+1)-1=5+↑n by omega,ih.1,ih.2 _ (by omega),
        ih.2 _ (by omega)];rfl
    intro j m
    rw [run,step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem input : initial a 4=a ∧ ∀ j, j≠4 → initial a j=initial false j := by
  refine ⟨by cases a <;> rfl,?_⟩
  intro j p
  by_cases k : j≤0
  · rw [initial,initial,row,left _ _ k,left _ _ k]
  by_cases l : 5<j
  · exact ((growth a 0).2 j (by omega)).trans ((growth false 0).2 j (by omega)).symm
  have : j=1 ∨ j=2 ∨ j=3 ∨ j=5 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> cases a <;> rfl

theorem unused :
    (∀ t≤1, run (initial a) t 25=false) ∧
    (∀ t≤209, run (initial a) t 331=false) ∧
    (∀ t≤3200, run (initial a) t 4514=false) := by
  refine ⟨?_,?_,?_⟩ <;> intro t h <;> apply (growth a t).2 <;> omega

theorem cleanOne : one a (!a)=run (initial a) 21 := by
  rw [one,←(first a).2,keep]

theorem cleanTwo : two a (!a) a=run (initial a) 535 := by
  have z := second a (!a)
  rw [Bool.not_not] at z
  rw [two,show LampHop.set (run (one a (!a)) 514) 331 a=run (one a (!a)) 514 from
      (congrArg (LampHop.set _ 331) z.symm).trans (keep _ _),cleanOne,←run_add]

theorem cleanThree : three a (!a) a (!a)=run (initial a) 7712 := by
  rw [three,show LampHop.set (run (two a (!a) a) 7177) 4514 (!a)=run (two a (!a) a) 7177 from
      (congrArg (LampHop.set _ 4514) (third a (!a) a).symm).trans (keep _ _),
      cleanTwo,←run_add]

theorem changes :
    run (initial a) 20 25=true ∧ run (initial a) 21 25=(!a) ∧
    run (initial a) 534 331=(!a) ∧ run (initial a) 535 331=a ∧
    run (initial a) 7711 4514=a ∧ run (initial a) 7712 4514=(!a) := by
  have p := second a (!a)
  have q := third a (!a) a
  rw [cleanOne,←run_add,Bool.not_not] at p
  rw [cleanTwo,←run_add] at q
  refine ⟨(first a).1,(first a).2,?_,p,?_,q⟩
  · obtain ⟨h,r⟩ := firstJoin a (!a)
    rw [show 534=21+(3+8*63)+6 by decide,run_add,run_add,←cleanOne,
      run_add,r,h.round,←LampHop.go_eq]
    exact (atBit (readyGo h 63) (show 6<8 by decide) 330).trans (previous a).1
  obtain ⟨h,r⟩ := secondJoin a (!a) a
  rw [show 7711=535+(1+8*896)+7 by decide,run_add,run_add,←cleanTwo,
    run_add,r,h.round,←LampHop.go_eq]
  exact (atBit (readyGo h 896) (show 7<8 by decide) 4513).trans (previous a).2

end Rule30.Quick.LampCourier
