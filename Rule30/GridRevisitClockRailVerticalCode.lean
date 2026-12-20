import Rule30.GridRevisitClockRailVertical

/-! A packed autocorrelation certificate for all nonzero shifts. -/
namespace Rule30.Grid.Revisit.ClockRail.Vertical
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 40000
set_option maxRecDepth 40000

variable {s n d i k t r q : Nat} {y : Row} {b : Bool}

theorem clean (j v m : Nat) (h : ∀r<2^m,v.testBit (j+r)=false) :
    (spread m v).testBit j=false := by
  induction m generalizing j with
  | zero => exact h 0 (by decide)
  | succ m ih =>
    rw [spread,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [Nat.pow_succ] at h
    rw [ih j (fun r l => h _ (by omega)),ih (2^m+j) (fun r l => by
      rw [show 2^m+j+r=j+(r+2^m) by omega];exact h _ (by omega))]
    rfl

theorem absent (v j : Nat) (h : ∀r<163,v.testBit (j+r)=false) :
    (signal v).testBit j=false := by
  simp only [signal,Nat.testBit_or,Nat.testBit_shiftRight]
  have a (k m : Nat) (l : k+2^m≤163) : (spread m v).testBit (k+j)=false := by
    exact clean _ _ _ (fun i u => by rw [show k+j+i=j+(k+i) by omega];exact h _ (by omega))
  have b := a 0 7 (by decide)
  rw [Nat.zero_add] at b
  rw [b,a 128 5 (by decide),a 160 1 (by decide),Nat.add_comm 162 j,h 162 (by decide)]
  rfl

theorem different (d j : Nat) (l : 0<d) (u : d<10695) (g : j<10695) :
    ¬∀i<163,(changes d).testBit (j+i)=false := by
  intro h
  have p := coverage ⟨d%15,by omega⟩ ⟨d/15,by omega⟩
  dsimp only at p
  rw [Nat.mod_add_div] at p
  have e := congrArg (fun w : Nat => w.testBit j) (p.resolve_left (by omega))
  dsimp only at e
  rw [Nat.testBit_mod_two_pow,absent _ _ h,Nat.testBit_two_pow_sub_one,
    decide_eq_true g] at e
  contradiction

theorem top (i : Nat) (h : 10695≤i) : cycleBits.testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : cycleBits<2^10695)
    (Nat.pow_le_pow_right (by decide) h))

theorem rotated (i : Nat) (h : i<32085) : triple.testBit i=wave i := by
  rw [raw,triple,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases g : i<10695
  · simp [show ¬10695≤i by omega,show ¬21390≤i by omega,Nat.mod_eq_of_lt g]
  by_cases l : i<21390
  · simp [top i (by omega),show 10695≤i by omega,show ¬21390≤i by omega,
      show i%10695=i-10695 by omega]
  simp [top i (by omega),top (i-10695) (by omega),show 10695≤i by omega,show 21390≤i by omega,
    show i%10695=i-21390 by omega]

theorem unique {t u : Nat} (h : ∀j<163,wave (t+j)=wave (u+j)) :
    t%10695=u%10695 := by
  by_cases l : t%10695=u%10695
  · exact l
  let d := (u%10695+10695-t%10695)%10695
  exfalso
  apply different d (t%10695) (by unfold d;omega) (by unfold d;omega) (by omega)
  intro i w
  have a : d<10695 := by unfold d;omega
  rw [changes,Nat.testBit_xor,Nat.testBit_shiftRight,rotated _ (by omega),rotated _ (by omega)]
  have c := h i w
  rw [raw,raw] at c ⊢
  rw [show (t%10695+i)%10695=(t+i)%10695 by omega,
    show (d+(t%10695+i))%10695=(u+i)%10695 by unfold d;omega,c,Bool.xor_self]

end Rule30.Grid.Revisit.ClockRail.Vertical
