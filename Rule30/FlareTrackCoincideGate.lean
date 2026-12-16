import Rule30.FlareTrackCoincideStep

/-! Three positive literal bits suffice to release, and every other triple rearms. No external gate is consulted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

def left (x : Row) (m : Nat) := x (siteAt m+6)
def middle (x : Row) (m : Nat) := run x 1 (siteAt m+6)
def right (x : Row) (m : Nat) := run x 5 (siteAt m+2)

def high (x : Row) (m : Nat) := left x m=true ∧ middle x m=true ∧ right x m=true

private theorem ordinary (l : t≠0) (a : t≠1) (r : t≠5) : sample t x m=true := by
  have e : slot t=full 16 := by rw [slot,if_neg l,if_neg a,if_neg r]
  rw [sample,e,full_bit,decide_eq_true (short ..)]

private theorem zero : sample 0 x m=left x m := by
  rw [sample,slot,if_pos rfl,Nat.testBit_xor,full_bit,decide_eq_true (short ..),
    zeroes_bit (by decide) (short ..),word_bit _ _ (by decide),Bool.true_xor,Bool.not_not]
  rfl

private theorem one : sample 1 (run x 1) m=middle x m := by
  rw [sample,slot,if_neg (by decide),if_pos rfl,Nat.testBit_xor,full_bit,decide_eq_true (short ..),
    zeroes_bit (by decide) (short ..),word_bit _ _ (by decide),Bool.true_xor,Bool.not_not]
  rfl

private theorem five : sample 5 (run x 5) m=right x m := by
  rw [sample,slot,if_neg (by decide),if_neg (by decide),if_pos rfl,Nat.testBit_xor,full_bit,decide_eq_true (short ..),
    zeroes_bit (by decide) (short ..),word_bit _ _ (by decide),Bool.true_xor,Bool.not_not]
  rfl

theorem taps : seen x m 11=true ↔ high x m := by
  simp only [seen,Bool.and_eq_true,high,and_assoc]
  rw [one,five,show run x 0=x by rfl,zero]
  simp only [true_and,and_true]
  repeat' first | rw [ordinary (by decide) (by decide) (by decide)] | simp only [true_and,and_true]

theorem reset (h : Armed x m) (e : ¬high x m) : Armed (run x 11) m :=
  rearmed h (Bool.eq_false_iff.mpr (mt taps.mp e))

theorem launch (h : Armed x m) (e : high x m) : Launched (run x 13) m :=
  (released h (taps.mpr e)).1

private def moves : First.Moves :=
  [(true,0x40404040),(true,0x800080),(false,0x1010100),(false,0x22002000),
   (true,0x80000800),(true,0x80008),(false,0x10100010),(false,0x40404040),
   (true,0x800080),(false,0x1010100),(false,0x11001000),(true,0x1001000),
   (true,0x2002000),(true,0x80000800),(true,0x40004)]

set_option maxHeartbeats 3000000 in
private theorem route : First.checks 93 0x44444444 (-4) 5 moves=true := by decide +kernel


theorem arrives (h : Launched x m) : first x (236+286*m) := by
  have p : Band x (siteAt m) 93 5 0x44444444 := by
    refine ⟨h.1,?_⟩
    have k : ∀ v : Fin 32,v.val.testBit 0=false → v.val.testBit 1=true →
        (0x44444444:Nat).testBit v.val=true := by decide +kernel
    exact k ⟨_,short x (siteAt m) 5⟩
      (by rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero];exact h.2.1)
      (by rw [word_bit _ _ (by decide),Int.natCast_one];exact h.2.2)
  obtain ⟨u,e,g⟩ := First.checked route p
    (by unfold First.Aligned siteAt;omega)
    (by rw [show moves.length=15 by decide];unfold siteAt;omega)
  rwa [show 236+286*m=u by unfold siteAt at e;omega]

theorem commit (h : Armed x m) (e : high x m) : first x (249+286*m) := by
  rw [show 249+286*m=13+(236+286*m) by omega]
  exact (arrives (launch h e)).shift (released h (taps.mpr e)).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide
