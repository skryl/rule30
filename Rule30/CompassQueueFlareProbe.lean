import Rule30.CompassQueueFlareCoupleRun
import Rule30.CompassQueueFlareKeyPrepare

/-! One physical bit, followed by a completely unrestricted upper
suffix, selects a switch state. Both branches have the same lower
nine cells and the same run time. -/
namespace Rule30.ForwardLoom.Switch.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Center (word_bit)
open Center.Reverse (word short)

def route (b : Bool) := if b then 0x393 else 0xcf
def value (b : Bool) : State := if b then .first else .second
def contact (n : Nat) := atSite n+15

def key (n : Nat) (x : Row) : Row := fun i =>
  if i<atSite n+6 then plate (atSite n) 15 i
  else if i<contact n then (202:Nat).testBit (i-(atSite n+6)).toNat
  else x i

private theorem valid (b : Bool) :
    (route b).testBit 0=true ∧ drift (route b) 15=6 ∧
    (preimage 10 (route b) (value b) 15).testBit (202+512*b.toNat)=true := by
  cases b <;> decide +kernel

theorem lower (n : Nat) (x : Row) :
    word (key n x) (atSite n+6) 9=202 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i<9
  · rw [word_bit _ _ e,key,if_neg (by omega),if_pos (by unfold contact;omega),
      show (atSite n+6+↑i-(atSite n+6)).toNat=i by omega]
  have g := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 9≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) g),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 202<2^9) g)]

theorem read (n : Nat) (x : Row) :
    word (key n x) (atSite n+6) 10=202+512*(x (contact n)).toNat := by
  rw [show 10=9+1 from rfl,splitWord,lower,
    show atSite n+6+↑(9:Nat)=contact n by unfold contact;omega]
  simp [word,key,show ¬contact n<atSite n+6 by unfold contact;omega]

theorem sample (n : Nat) (x : Row) :
    Packet (run (key n x) 15) n (value (x (contact n))) ∧ Clear (key n x) (atSite n) 15 := by
  obtain ⟨p,g,h⟩ := valid (x (contact n))
  apply execute (w:=10) (by decide) p
  rw [phaseAt,g]
  constructor
  · intro i hi
    rw [key,if_pos hi,plate]
    apply same
    omega
  rw [read]
  exact h

def center (w : Tape) := atSite (base w)
def pin (w : Tape) := contact (base w)
def prompt (w : Tape) (x : Row) :=
  fuse (center w-15) (guide (center w) (controller (coast w.length) w) 15)
    (key (base w) x)

theorem high (w : Tape) (x : Row) (i : Int) (h : pin w≤i) : prompt w x i=x i := by
  dsimp only [pin,contact] at h
  rw [prompt,fuse,if_neg (by unfold center;omega),key,if_neg (by omega),
    if_neg (by unfold contact;omega)]

theorem low (w : Tape) (x y : Row) (i : Int) (h : i<pin w) : prompt w x i=prompt w y i := by
  simp only [prompt,fuse,key,if_pos (show i<contact (base w) from h)]

theorem advance (w : Tape) (x : Row) :
    Packet (run (key (base w) x) 15) (base w) (value (x (pin w))) ∧
    run (prompt w x) 15=load (coast w.length) w (run (key (base w) x) 15) := by
  obtain ⟨p,g⟩ := sample (base w) x
  exact ⟨p,install (calibrated (coast w.length) w) g⟩

end Rule30.ForwardLoom.Switch.Probe
