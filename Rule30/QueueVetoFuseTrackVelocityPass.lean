import Rule30.QueueVetoFuseTrackVelocityHits

/-! The bit shifts in one transition implement signed displacement,
discard an offset only when it can never return, and increment the
counter exactly at zero. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity.Hits
open Center.Masks (repeatBlock repeat_bit)
set_option maxRecDepth 8192
set_option Elab.async false

def site (k : Nat) (d : Int) := 144*k+(64+d).toNat

def addHit (k : Nat) (d : Int) := if d=0 then k+1 else k

variable {x y : Meter} {v D k : Nat} {d e : Int}

theorem lane (w k : Nat) (l : k<12) (a : -38≤d) (b : d≤38) :
    (repeatBlock 144 w 4).testBit (site k d)=w.testBit (64+d).toNat := by
  rw [repeat_bit,decide_eq_true (by unfold site;omega : site k d<144*2^4),
    Bool.true_and,show site k d%144=(64+d).toNat by unfold site;omega]

theorem within (h : Safe x) (r : x.bits.testBit (site k d)=true) : k<x.width := by
  apply Nat.lt_of_not_ge
  intro b
  have l : x.bits<2^(site k d) :=
    Nat.lt_of_lt_of_le h.2.2.2 (Nat.pow_le_pow_right (by decide) (by unfold site;omega))
  rw [Nat.testBit_lt_two_pow l] at r
  contradiction

theorem shiftBit (h : x.bits.testBit (site k d)=true)
    (g : d+↑(inc x D)=e+↑(dec x D)) (a : -38≤d) (b : -38≤e) :
    (moved x D).testBit (site k e)=true := by
  rw [moved,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    decide_eq_true (by unfold site;omega : dec x D+site k e≥inc x D),
    Bool.true_and,show dec x D+site k e-inc x D=site k d by unfold site;omega]
  exact h

theorem passBit (h : (moved x D).testBit (site k e)=true)
    (l : k<12) (a : -38≤e) (b : e≤38) (p : e≤↑y.post) :
    (update y x D).testBit (site (addHit k e) e)=true := by
  by_cases z : e=0
  · rw [addHit,if_pos z,update,Nat.testBit_or,Bool.or_eq_true]
    right
    rw [Nat.testBit_shiftLeft,
      decide_eq_true (by unfold site;omega : site (k+1) e≥144),Bool.true_and,
      show site (k+1) e-144=site k e by unfold site;omega,
      Nat.testBit_and,h,Bool.true_and,center,lane _ _ l a b,
      Nat.testBit_two_pow,decide_eq_true (by omega : 64=(64+e).toNat)]
  rw [addHit,if_neg z,update,Nat.testBit_or,Bool.or_eq_true]
  left
  rw [Nat.testBit_and,h,Bool.true_and,Nat.testBit_xor,zone,center,
    lane _ _ l a b,lane _ _ l a b,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega : (64+e).toNat<65+y.post),
    decide_eq_false (by omega : ¬64=(64+e).toNat)]
  rfl

theorem copyBit (g : update y x D &&& y.bits=update y x D)
    (h : (update y x D).testBit k=true) : y.bits.testBit k=true := by
  have b := congrArg (fun u : Nat => u.testBit k) g
  dsimp only at b
  rwa [Nat.testBit_and,h,Bool.true_and] at b

end Rule30.QueueVeto.FuseTrack.Velocity.Hits
