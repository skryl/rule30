import Rule30.ForwardLoomToggle

/-! The high tag and the low tag respond differently to the same
one-bit control. Here the low tag reaches a permanent shield. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)

def raised (x : Row) (n : Nat) := Copy.flip x (atSite n+2)

variable {x : Row} {n t : Nat} {b : Bool}

theorem Packet.changed (h : Packet x n b) :
    Base (raised x n) (atSite n) 124 ∧
    word (raised x n) (atSite n) 10=word x (atSite n) 10 ^^^ 4 := by
  constructor
  · intro i hi
    rw [raised,Copy.flip,if_neg (by omega),h.1 _ hi]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,show 4=2^2 by decide,Nat.testBit_two_pow]
  by_cases e : i<10
  · rw [word_bit _ _ e,word_bit _ _ e,raised,Copy.flip]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),decide_eq_false (by omega)]
  rfl

theorem closure (h : Base x (atSite n) 124) (e : word x (atSite n) 10=0x265) :
    Band x (gate n) 122 12 (absorb 0) := by
  have a : atSite n=gate n+2 := by dsimp [atSite,gate,site];omega
  constructor
  · intro i hi
    rw [h _ (by omega),a]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    omega
  rw [word,h _ (by omega),word,h _ (by omega),
    show gate n+1+1=atSite n by omega,e,
    show 124+(gate n-atSite n)=122 by omega,
    show 124+(gate n+1-atSite n)=123 by omega]
  decide +kernel

theorem closing (h : Band x (gate n) 122 12 (absorb 0)) (ht : t≤7) :
    Band (run x t) (gate n) (122+39*↑t) 12 (absorb t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have v := (ih (by omega)).next (locked (by omega))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (122:Int)+39*↑t+39=122+39*↑(t+1:Nat) by omega] at v
    exact v

set_option maxHeartbeats 2000000 in
private theorem stay : ∀ t : Fin 11,
    Fixed 9 (18+39*↑t.val) (shield t.val) (shield ((t.val+1)%11)) := by decide +kernel

set_option exponentiation.threshold 4096 in
private theorem finalMask {u : Nat} (h : (absorb 7).testBit u=true) :
    (shield 6).testBit (u%512)=true := by
  rw [show absorb 7=2^330 ||| 2^1354 ||| 2^2378 ||| 2^3402 by decide +kernel] at h
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rw [show u%512=330 by omega]
  decide +kernel

theorem closed (h : Band x (gate n) 122 12 (absorb 0)) (t : Nat) :
    Band (run x (7+t)) (gate n) (18+39*↑((6+t)%11)) 9 (shield ((6+t)%11)) := by
  induction t with
  | zero =>
    have v := closing h (by decide : 7≤7)
    refine ⟨v.1.phase (by decide +kernel),?_⟩
    rw [←Register.clip _ _ (by decide : 9≤12)]
    exact finalMask v.2
  | succ t ih =>
    have f := ih.next (fixed (by decide) (stay ⟨(6+t)%11,by omega⟩))
    dsimp only at f
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show ((6+t)%11+1)%11=(6+(t+1))%11 by omega] at f
    apply f.phase
    omega

theorem silence (h : Base x (atSite n) 124) (e : word x (atSite n) 10=0x265) :
    ¬rings x := by
  rintro ⟨t,u⟩
  have z := closure h e
  by_cases ht : t≤7
  · exact (closing z ht).1.quiet (by dsimp [gate];omega) (by dsimp [gate];omega) u
  rw [show t=7+(t-7) by omega] at u
  exact (closed z (t-7)).1.quiet (by dsimp [gate];omega) (by dsimp [gate];omega) u

theorem Packet.suppressed (h : Packet x n true) : ¬rings (raised x n) := by
  apply silence h.changed.1
  rw [h.changed.2,show word x (atSite n) 10=609 from h.read]
  decide

end Rule30.ForwardLoom.Toggle
