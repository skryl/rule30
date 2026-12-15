import Rule30.CompassQueueFlareProbeResult
import Rule30.CompassQueueFlareGrowthSwitch

/-! Two independent literal cell inputs, with all other cells
fixed, select three register states according to their sum. -/
namespace Rule30.ForwardLoom.Switch.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Center (word_bit)
open Center.Reverse (word short)

def value (b c : Bool) : State :=
  if b then if c then .first else .third else if c then .third else .second

def route (b c : Bool) := if b && c then 0x2793 else 0xccf
def bits (b c : Bool) := 0x3eb91e+64*b.toNat+c.toNat
def cut (w : Tape) := atSite (base w)+8

variable (w : Tape) (b c : Bool)

def key : Row := fun i =>
  if i<cut w then plate (atSite (base w)) 20 i else
    (bits b c).testBit (i-cut w).toNat

def east :=
  fuse (atSite (base w)-20) (guide (atSite (base w)) (controller (coast w.length) w) 20)
    (key w b c)

def due := 20+duration w.length
def board := Toggle.join (east w b c) (due w)
def contact := run (key w b c) 20

private theorem valid :
    (route b c).testBit 0=true ∧ drift (route b c) 20=8 ∧
    (preimage 10 (route b c) (value b c) 20).testBit (bits b c%2^10)=true := by
  cases b <;> cases c <;> decide +kernel

theorem packed : word (key w b c) (cut w) 10=bits b c%2^10 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases h : i<10
  · rw [word_bit _ _ h,key,if_neg (by omega),decide_eq_true h,Bool.true_and,
      show (cut w+↑i-cut w).toNat=i by omega]
  rw [decide_eq_false h,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem sample : Packet (contact w b c) (base w) (value b c) ∧
    Clear (key w b c) (atSite (base w)) 20 := by
  obtain ⟨p,g,h⟩ := valid b c
  apply execute (w:=10) (by decide) p
  rw [phaseAt,g,←cut]
  constructor
  · intro i hi
    rw [key,if_pos hi,plate]
    apply same
    unfold cut
    omega
  rw [packed]
  exact h

theorem advance :
    run (east w b c) 20=load (coast w.length) w (contact w b c) :=
  install (calibrated (coast w.length) w) (sample w b c).2

theorem higher (i : Int) (h : cut w≤i) :
    board w b c i=(bits b c).testBit (i-cut w).toNat := by
  dsimp [cut] at h
  rw [board,Toggle.join,if_neg (by dsimp [Toggle.ray];dsimp [atSite,site] at h;omega),
    east,fuse,if_neg (by omega),key,if_neg (by unfold cut;omega)]

theorem lower (b' c' : Bool) (i : Int) (h : i<cut w) :
    board w b c i=board w b' c' i := by
  simp only [board,Toggle.join,east,fuse,key,if_pos h]

end Rule30.ForwardLoom.Switch.Twin
