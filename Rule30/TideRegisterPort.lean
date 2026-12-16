import Rule30.TideRegisterFilter

/-! At phase 18 site 33 is normally high. A late flip writes zero.
The following six cells one tick later determine which bit was written. -/
namespace Rule30.TideKernel.Watch
open Cursor (drive ticks)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable {x y z r n t u d : Nat}

theorem trim (e : x%2^(n+1)=y%2^(n+1)) (r : Nat) : tick r x%2^n=tick r y%2^n := by
  have g (i : Nat) (l : i<(n+1)) : x.testBit i=y.testBit i := by
    have a := congrArg (fun z : Nat => z.testBit i) e
    dsimp only at a
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true l] at a
    exact a
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases h : j<n
  · rw [decide_eq_true h,Bool.true_and,Bool.true_and]
    change (((x <<< 1) ||| drive r) ^^^ (x ||| (x >>> 1))).testBit j=
      (((y <<< 1) ||| drive r) ^^^ (y ||| (y >>> 1))).testBit j
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,g j (by omega),g (j-1) (by omega),g (1+j) (by omega)]
  rw [decide_eq_false h,Bool.false_and,Bool.false_and]

theorem lowerEq (e : x%2^n=y%2^n) (l : d≤n) : x%2^d=y%2^d := by
  have g := congrArg (fun v => v%2^d) e
  simpa only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)] using g

theorem erase (x : Nat) (l : n≤d) : (x ^^^ 2^d)%2^n=x%2^n := by
  rw [Nat.xor_mod_two_pow,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 l),Nat.xor_zero]

theorem oneMore (g : x%2^n=y) :
    x%2^(n+1)=y ∨ x%2^(n+1)=y+2^n := by
  have h := Nat.mod_add_div (x%2^(n+1)) (2^n)
  rw [Nat.pow_succ,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,g] at h
  rw [Nat.pow_succ]
  rcases Nat.mod_two_eq_zero_or_one (x/2^n) with e|e
  · rw [e,Nat.mul_zero,Nat.add_zero] at h;exact Or.inl h.symm
  rw [e,Nat.mul_one] at h;exact Or.inr h.symm

def plain (r i : Nat) := low r+2^27*i

theorem packedWide (h : wide t x=true) (e : t%22=r) :
    ∃i : Fin 512,(upper r).testBit i.val=true ∧ x%2^36=plain r i.val := by
  subst r
  have a := (Bool.and_eq_true _ _).mp h
  have q : x%2^27=low (t%22) := of_decide_eq_true a.1
  exact ⟨⟨x/2^27%512,by omega⟩,a.2,by unfold plain;dsimp only;omega⟩

theorem lowWide (h : wide t x=true) : x%2^27=low (t%22) :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

theorem writeWide (h : wide t x=true) (e : t%22=18) : wide t (x ^^^ 2^27)=true := by
  have q : ∀i : Fin 512,(upper 18).testBit i.val=true →
      wide 18 (plain 18 i.val ^^^ 2^27)=true := by decide +kernel
  obtain ⟨i,hg,w⟩ := packedWide h e
  refine (sameWide (y:=plain 18 i.val ^^^ 2^27) ?_ _).trans ?_
  · rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,w,
      show plain 18 i.val%2^36=plain 18 i.val by rw [←w,Nat.mod_mod]]
  unfold wide;rw [e];exact q i hg

def decode (z : Nat) := (0x5011511110111111:Nat).testBit (z/2^27%64)

theorem pulse {x y : Nat} (e : x%2^36=y%2^36) : x.testBit 27=y.testBit 27 := by
  have g := congrArg (fun z => z.testBit 27) e
  dsimp only at g
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at g
  exact g

theorem readback (e : x%2^36=y%2^36) : decode x=decode y := by
  unfold decode;rw [show x/2^27%64=y/2^27%64 by omega]

theorem quietHigh (h : wide t x=true) (e : t%22=17) : (tick t x).testBit 27=true := by
  have q : ∀i : Fin 512,(upper 17).testBit i.val=true →
      (tick 17 (plain 17 i.val)).testBit 27=true := by decide +kernel
  obtain ⟨i,hg,w⟩ := packedWide h e
  rw [show tick t x=tick 17 x by unfold tick drive;rw [show t%11=17%11 by omega]]
  have g : x%2^(35+1)=plain 17 i.val%2^(35+1) := by rw [←w,Nat.mod_mod]
  have f := congrArg (fun z => z.testBit 27) (trim g 17)
  dsimp only at f
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at f
  exact Eq.trans f (q i hg)

theorem retrieve (h : wide t x=true) (e : t%22=18) :
    decode (tick t x)=x.testBit 27 := by
  have q : ∀i : Fin 512,(upper 18).testBit i.val=true →
      decode (tick 18 (plain 18 i.val))=(plain 18 i.val).testBit 27 := by decide +kernel
  obtain ⟨i,hg,w⟩ := packedWide h e
  have g : x%2^(35+1)=plain 18 i.val%2^(35+1) := by rw [←w,Nat.mod_mod]
  rw [show tick t x=tick 18 x by unfold tick drive;rw [show t%11=18%11 by omega],
    pulse g,←q i hg,decode,decode,show tick 18 x/2^27%64=tick 18 (plain 18 i.val)/2^27%64 by
      have := trim g 18;omega]

end Rule30.TideKernel.Watch
