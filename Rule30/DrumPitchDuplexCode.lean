import Rule30.DrumPitchCarry

/-! Two independent outstanding bits. The entry representation, two read modes and a quiet group share the same four-state core. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev Data := Fin 4
abbrev Mode := Fin 4

def mk (a b : Bool) : Data := ⟨2*a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩
def front (u : Data) := decide (2≤u.val)
def rear (u : Data) := decide (u.val%2=1)
def turn (r : Bool) (u : Data) := if r then mk (rear u) (front u) else u
def invert (u : Data) := mk (!front u) (rear u)
def reverseAt (r : Bool) (u : Data) := turn r (invert (turn r u))

def core (u : Data) := [975945,730185,107593,205897][u.val]!
def door (u : Data) := [156745,1008713,40009,253001][u.val]!
def source (g : Mode) (u : Data) :=
  if g=0 then feed (rear u) (front u) else if g=1 then door u else core u
def dest (a r : Bool) (u : Data) := if a then door (turn r u) else core (turn r u)
def lit (g : Mode) := decide (g≠3)
def repeatMode (g : Mode) : Mode := if g=3 then 3 else 2
def active (g : Mode) := decide (g.val<2)

def cmd (g : Mode) : List Nat := [
  [153202, 152110, 366707, 153202, 152112, 512751, 153202, 153202, 153202, 153269, 369818, 153202, 153202, 153202, 153202],
  [153202, 153202, 153202, 153277, 171174, 153202, 152283, 433902, 153202, 153269, 369818, 153202, 153202, 153202, 153202],
  [152112, 63047, 153202, 153202, 153445, 169116, 153202, 153202, 153202, 153269, 369818, 153202, 153202, 153202, 153202],
  [152112, 427779, 153202, 153202, 153202, 152995, 117592, 153202, 153202, 153202, 153450, 342928, 153202, 153202, 153202]][g.val]!
def dock (a r : Bool) : List Nat := [
  [153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202],
  [152112, 63047, 153202, 153202, 153202, 152100, 170114, 153202, 153202, 153202, 153357, 218501, 153202, 153202, 153202],
  [152112, 63047, 153202, 152112, 427779, 153202, 153202, 153202, 153259, 100031, 153202, 153202, 153202, 152897, 439978],
  [152112, 63047, 153202, 152112, 63047, 153202, 153202, 153202, 153259, 100031, 153202, 153202, 153202, 152897, 439978]][2*a.toNat+r.toNat]!

theorem sizeCmd : ∀g,(cmd g).length=15 := by decide +kernel
theorem sizeDock : ∀a r,(dock a r).length=15 := by decide +kernel
set_option maxHeartbeats 30000000 in
theorem safeCmd : ∀g,(cmd g).all safe=true := by decide +kernel
set_option maxHeartbeats 30000000 in
theorem safeDock : ∀a r,(dock a r).all safe=true := by decide +kernel

theorem input : ∀u,(source 0 u).testBit 11=front u ∧ (source 0 u).testBit 17=rear u ∧
    (door u).testBit 11=front u ∧ (door u).testBit 16=rear u ∧
    (core u).testBit 11=false ∧ (core u).testBit 19=(!front u) ∧
    (core u).testBit 15=(!rear u) := by decide +kernel

theorem oriented : ∀r s u,turn (xor r s) (turn r u)=turn s u := by decide +kernel
theorem correction : ∀r u,turn r (reverseAt r u)=invert (turn r u) := by decide +kernel
theorem effect : ∀r s u,front (turn s (reverseAt r u))=
    xor (front (turn s u)) (decide (r=s)) := by decide +kernel

end Rule30.DrumPitch.Carry.Duplex
