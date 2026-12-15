import Rule30.ForwardLoomToggleWest

/-! The western command meets a real packet, or just unperturbed
periodic cells. Exactly one of the three alternatives reports. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)

variable {x : Row} {t : Nat}

theorem caught (h : Band x 4 120 12 (capture 0)) (t : Nat) :
    Band (run x t) 4 (120+39*↑(t%11)) 12 (capture (t%11)) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have v := ih.next (sealedStep (by omega))
    rw [show (t%11+1)%11=(t+1)%11 by omega] at v
    apply v.phase
    dsimp [back]
    omega

theorem captured (h : Base x 4 120) (a : word x 4 12=0x612 ∨ word x 4 12=0xad2) :
    ¬rings x := by
  have q : Band x 4 120 12 (capture 0) := by
    refine ⟨h,?_⟩
    rcases a with e|e <;> rw [e] <;> decide +kernel
  rintro ⟨t,f⟩
  exact (caught q t).1.quiet (by decide) (by omega) f

theorem passing (h : Band x 4 120 10 (emerge 0)) (e : t≤8) :
    Band (run x t) 4 (120+39*↑t) 10 (emerge t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have v := (ih (by omega)).next (openStep (by omega))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (120:Int)+39*↑t+39=120+39*↑(t+1:Nat) by omega] at v
    exact v

theorem passed (h : Base x 4 120) (a : word x 4 10=0x312) : first x 16 := by
  have q : Band x 4 120 10 (emerge 0) := by
    refine ⟨h,?_⟩
    rw [a]
    decide +kernel
  have p := passing q (by decide : 8≤8)
  have u : Wave (run x 8) (site 0) 10 := by
    refine ⟨p.1.phase (by decide +kernel),?_⟩
    change (flight 10).testBit (word (run x 8) 4 5)=true
    rw [←Register.clip _ _ (by decide : 5≤10)]
    have a := p.2
    rw [show emerge 8=2^48 ||| 2^304 ||| 2^560 ||| 2^816 by decide +kernel] at a
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at a
    rw [show word (run x 8) 4 10%2^5=16 by omega]
    decide
  apply first.shift (u.signal (by decide))
  intro j hj
  exact (passing q (by omega : j≤8)).1.quiet (by decide) (by omega)

theorem meet (x : Row) :
    Base (join x 0) 4 120 ∧ word (join x 0) 4 12=2+16*word x 8 8 := by
  constructor
  · intro i hi
    rw [join,if_pos (by dsimp [ray];omega)]
    simp only [west]
    rw [if_neg (by omega),plain]
    apply same
    omega
  have l : word (join x 0) 8 8=word x 8 8 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : i<8
    · rw [Center.word_bit _ _ e,Center.word_bit _ _ e,join,if_neg (by dsimp [ray];omega)]
    have p := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 8≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p)]
  rw [word,word,word,word,show (4:Int)+1+1+1+1=8 by decide,l]
  change 0+2*(1+2*(0+2*(0+2*word x 8 8)))=_
  omega

theorem acceptPacket (h : Packet x 0 false) : first (join x 0) 16 := by
  apply passed (meet x).1
  rw [←Register.clip _ _ (by decide : 10≤12),(meet x).2,←Register.clip _ _ (by decide : 8≤10)]
  change (2+16*(word x (atSite 0) 10%2^8))%2^10=0x312
  rcases (show _ ∨ _ from h.read) with e|e <;> rw [e] <;> decide

theorem rejectPacket (h : Packet x 0 true) : ¬rings (join x 0) := by
  apply captured (meet x).1
  left
  rw [(meet x).2,←Register.clip _ _ (by decide : 8≤10)]
  change 2+16*(word x (atSite 0) 10%2^8)=0x612
  rw [show word x (atSite 0) 10=609 from h.read]

theorem rejectQuiet (h : ∀ i≤(15:Int), x i=plain 0 i) : ¬rings (join x 0) := by
  apply captured (meet x).1
  right
  rw [(meet x).2]
  simp only [word]
  repeat rw [h _ (by decide)]
  decide +kernel

end Rule30.ForwardLoom.Toggle
