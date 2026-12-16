import Rule30.DrumEastLampThreeTable

/-! Three independent input cells. Each plain slot toggles one of the
two data bits, leaving the address and the other data bit intact.
Two diagnostic overrides test the two ports independently. -/
namespace Rule30.DrumEast.Lamp.Three
open DrumMirror.Rail (Held check)
open Packet Plan.Packed
open Roll (plain safePlain)
open EdgeTrain (put edit)
open Recurrent (frame frame_add)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

def start (a b c : Bool) :=
  initial ^^^ Dual.mask 13 (!a) ^^^ Dual.mask 68 b ^^^ Dual.mask 90 c

def core (a : Bool) : Nat := if a then 730185 else 205897
def early (a b c : Bool) := evolve (join 1 19 153202 (word a b c)) 1
def edited (a b c w : Bool) := evolve (edit (early a b c) 534 w) 12

def earlyBit (a b c : Bool) := if a then b || c else !c
def lateBit (a b : Bool) := !(a && b)
def dataB (a b v : Bool) := if a then v else b
def dataC (a c w : Bool) := if a then c else w

theorem selected : ∀a b c, (start a b c).testBit 13=a ∧
    (start a b c).testBit 68=b ∧ (start a b c).testBit 90=c := by decide +kernel

theorem isolated (a b c : Bool) (i : Nat) (h : i≠13) (k : i≠68) (l : i≠90) :
    (start a b c).testBit i=initial.testBit i := by
  rw [start,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,
    Dual.maskOff h,Dual.maskOff k,Dual.maskOff l]
  simp

theorem loaded : ∀a b c,check 660 (word a b c) (plain 225)
    (unpack 225 710 (setup a b c)) 710 (start a b c)=true := by decide +kernel

theorem cells : ∀a b c, (word a b c).testBit 17=a ∧
    (word a b c).testBit 655=b ∧ (word a b c).testBit 521=c := by decide +kernel

theorem lampCheck : ∀a b c,check 20 (core a) (plain 3)
    (unpack 3 660 (pilot a b c)) 660 (word a b c)=true := by decide +kernel

theorem pilotBit : ∀a,(evolve (join 1 19 153202 (core a)) 8).testBit 22=a := by
  decide +kernel

theorem earlyCheck : ∀a b c,(early a b c).testBit 534=earlyBit a b c := by
  decide +kernel

theorem lateCheck : ∀a b c w,check 652 (late a b c w) (plain 3)
    (unpack 3 653 (reach a b c w)) 653 (edited a b c w)=true ∧
    (late a b c w).testBit 517=lateBit a b := by decide +kernel

theorem updated : ∀a b c w v,
    check 660 (word a (dataB a b v) (dataC a c w)) (plain 86)
      (unpack 86 652 (restore a b c w v)) 652 (edit (late a b c w) 517 v)=true := by
  decide +kernel

abbrev Gate := Fin 256
def delay (g : Gate) := (witnesses >>> (14*g.val+10)) % 16
def offset (g : Gate) := (witnesses >>> (14*g.val)) % 1024
def value (g : Gate) (a b c : Bool) := g.val.testBit (a.toNat+2*b.toNat+4*c.toNat)

theorem taps : ∀g,delay g≤11 ∧ offset g+1+2*delay g≤660 ∧
    ∀a b c,(evolve (word a b c) (delay g)).testBit (offset g)=value g a b c := by
  decide +kernel

end Rule30.DrumEast.Lamp.Three
