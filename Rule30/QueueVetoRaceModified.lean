import Rule30.QueueVetoRaceTruth

/-! Applying the compact command update to the actual post-edit
samples recomputes the second time and the address. The same
mathematical rule works when no edit is made. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def after (a b i j : Bool) (t : Nat) :=
  edit (movie a b i j t) t (pulses a i j t)

def edited (a b i j : Bool) : View :=
  fun t k => after a b i j t (rank a b k+↑t)

def schedule (a b i j : Bool) := Needle.walk (program a b) (edited a b i j) 1

variable (a b i j : Bool)

theorem plain : edited a b false false=scene a b := by
  funext t k
  rw [edited,after,natural,scene]
  simp [pulses,edit,Ruler.frame]

namespace Packed

def post (a b i j : Bool) (t : Nat) :=
  alter 844 (lane 844 (seed a b 6) (pulses a i j) t) (pulses a i j t) >>> 876

theorem changed (t : Nat) : Top (after a b i j t) (32+↑t) (post a b i j t) := by
  have h := (altered (atTime a b i j t) (pulses a i j t)).higher 876
  rwa [show (t:Int)-↑(844:Nat)+↑(876:Nat)=32+↑t by omega] at h

theorem readings (k : Fin 4) (t : Nat) :
    edited a b i j t k.val=(post a b i j t).testBit (offset k.val) := by
  rw [edited,taps,show 32+↑(offset k.val)+↑t=(32:Int)+↑t+↑(offset k.val) by omega]
  exact changed a b i j t _

theorem returns : ∀a b i j,
    post a b i j 16=data (a ^^ i) b ∧
    post a b i j (due (a ^^ i))=data (a ^^ i) (b ^^ j) :=
  by decide +kernel

theorem checks : ∀a b i j,
    (post a b i j 0).testBit 5=true ∧
    (post a b i j 8).testBit 3=a ∧ (post a b i j 8).testBit 2=b ∧
    (post a b i j 16).testBit 3=(a ^^ i) ∧ (post a b i j 48).testBit 0=true ∧
    (post a b i j (due (a ^^ i))).testBit 2=(b ^^ j) :=
  by decide +kernel

end Packed

theorem replay :
    edited a b i j 0 0=true ∧
    edited a b i j 8 1=a ∧ edited a b i j 8 2=b ∧
    edited a b i j 16 1=(a ^^ i) ∧ edited a b i j 48 3=true ∧
    edited a b i j (due (a ^^ i)) 2=(b ^^ j) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := Packed.checks a b i j
  refine ⟨(Packed.readings a b i j 0 0).trans h0,
    (Packed.readings a b i j 1 8).trans h1,
    (Packed.readings a b i j 2 8).trans h2,
    (Packed.readings a b i j 1 16).trans h3,
    (Packed.readings a b i j 3 48).trans h4,
    (Packed.readings a b i j 2 _).trans h5⟩

theorem firstStamp : schedule a b i j 1=⟨3,16⟩ := by
  obtain ⟨h0,h1,h2,_⟩ := replay a b i j
  change Needle.advance (program a b) (edited a b i j) 0 ⟨1,0⟩=_
  rw [Needle.advance,Needle.write,Needle.head,h0]
  change (⟨3,16+(0+Needle.pack (edited a b i j 8) 1 [a,b])⟩ : Stamp)=_
  rw [Needle.pack,Needle.pack,show 1+1=2 by decide,h1,h2,if_pos rfl,if_pos rfl]
  rfl

theorem secondStamp :
    schedule a b i j 2=⟨if a ^^ i then 4 else 3,due (a ^^ i)⟩ := by
  obtain ⟨_,_,_,h3,h4,_⟩ := replay a b i j
  change Needle.advance (program a b) (edited a b i j) 1 (schedule a b i j 1)=_
  rw [firstStamp,Needle.advance,Needle.write,Needle.head,h3]
  cases a ^^ i with
  | false => rfl
  | true =>
    change (⟨4,64+(0+Needle.pack (edited a b i j 48) 3 [true])⟩ : Stamp)=_
    rw [Needle.pack,h4,if_pos rfl]
    rfl

theorem modifiedHeads :
    Needle.head (edited a b i j) 1 (schedule a b i j 1)=(a ^^ i) ∧
    Needle.head (edited a b i j) 2 (schedule a b i j 2)=(b ^^ j) := by
  rw [firstStamp,secondStamp]
  exact ⟨(replay a b i j).2.2.2.1,(replay a b i j).2.2.2.2.2⟩

end Rule30.QueueVeto.Race
