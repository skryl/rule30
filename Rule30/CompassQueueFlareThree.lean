import Rule30.CompassQueueFlareProbeResult
import Rule30.CompassQueueFlareGrowthSwitch

/-! Three independent literal cell inputs, with all other cells
fixed, select three register states by a three-input truth table. -/
namespace Rule30.ForwardLoom.Switch.Three
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Center (word_bit)
open Center.Reverse (word short)

def value (a b c : Bool) : State :=
  if c then .third else if !a && b then .first else .second

def route (a b c : Bool) := if c then 0x600f81 else if !a && b then 0x603e01 else 0x600ea1
def bits (a b c : Bool) := 0x7d3a905f68 ^^^ (4096*a.toNat+32*b.toNat+c.toNat)
def cut (w : Tape) := atSite (base w)+8

variable (w : Tape) (a b c : Bool)

def key : Row := fun i =>
  if i<cut w then plate (atSite (base w)) 23 i else
    (bits a b c).testBit (i-cut w).toNat

def east :=
  fuse (atSite (base w)-23) (guide (atSite (base w)) (controller (coast w.length) w) 23)
    (key w a b c)

def due := 23+duration w.length
def board := Toggle.join (east w a b c) (due w)
def contact := run (key w a b c) 23

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem valid :
    (route a b c).testBit 0=true ∧ drift (route a b c) 23=8 ∧
    (preimage 14 (route a b c) (value a b c) 23).testBit (bits a b c%2^14)=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem packed : word (key w a b c) (cut w) 14=bits a b c%2^14 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases h : i<14
  · rw [word_bit _ _ h,key,if_neg (by omega),decide_eq_true h,Bool.true_and,
      show (cut w+↑i-cut w).toNat=i by omega]
  rw [decide_eq_false h,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem sample : Packet (contact w a b c) (base w) (value a b c) ∧
    Clear (key w a b c) (atSite (base w)) 23 := by
  obtain ⟨p,g,h⟩ := valid a b c
  apply execute (w:=14) (by decide) p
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
    run (east w a b c) 23=load (coast w.length) w (contact w a b c) :=
  install (calibrated (coast w.length) w) (sample w a b c).2

theorem higher (i : Int) (h : cut w≤i) :
    board w a b c i=(bits a b c).testBit (i-cut w).toNat := by
  dsimp [cut] at h
  rw [board,Toggle.join,if_neg (by dsimp [Toggle.ray];dsimp [atSite,site] at h;omega),
    east,fuse,if_neg (by omega),key,if_neg (by unfold cut;omega)]

theorem lower (a' b' c' : Bool) (i : Int) (h : i<cut w) :
    board w a b c i=board w a' b' c' i := by
  simp only [board,Toggle.join,east,fuse,key,if_pos h]

end Rule30.ForwardLoom.Switch.Three
