import Rule30.QueueVetoSwellTruth

/-! Use the actual post-edit moving samples with the compact
reader. A change of the first generated bit can change the time
of the second, so we recompute the latter on each trajectory. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)

def edited (a b i j : Bool) : View :=
  fun t k => movie a b i j (1+t) (rank a b k+↑(1+t:Nat))

def schedule (a b i j : Bool) := Needle.walk (program a b) (edited a b i j) 1

variable (a b i j : Bool)

theorem unedited : edited a b false false=scene a b := by
  funext t k
  rw [edited,plain,position]

def probe (a b i j : Bool) (t k : Nat) :=
  (packed a b i j (1+t)).testBit (offset k+(1+t))

theorem readings (k : Fin 4) (t : Nat) :
    edited a b i j t k.val=probe a b i j t k.val := by
  rw [edited,taps,show 6+↑(offset k.val)+↑(1+t:Nat)=(6:Int)+↑(offset k.val+(1+t):Nat) by omega]
  exact tracked a b i j _ _

theorem checks : ∀a b i j,
    probe a b i j 0 0=true ∧
    probe a b i j 8 1=a ∧ probe a b i j 8 2=b ∧
    probe a b i j 16 1=(a ^^ i) ∧ probe a b i j 48 3=false ∧
    probe a b i j (due (a ^^ i)) 2=(b ^^ j) :=
  by decide +kernel

theorem replay :
    edited a b i j 0 0=true ∧
    edited a b i j 8 1=a ∧ edited a b i j 8 2=b ∧
    edited a b i j 16 1=(a ^^ i) ∧ edited a b i j 48 3=false ∧
    edited a b i j (due (a ^^ i)) 2=(b ^^ j) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := checks a b i j
  refine ⟨(readings a b i j 0 0).trans h0,
    (readings a b i j 1 8).trans h1,
    (readings a b i j 2 8).trans h2,
    (readings a b i j 1 16).trans h3,
    (readings a b i j 3 48).trans h4,
    (readings a b i j 2 _).trans h5⟩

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
    change (⟨4,64+(0+Needle.pack (edited a b i j 48) 3 [false])⟩ : Stamp)=_
    rw [Needle.pack,h4,if_pos rfl]
    rfl

theorem modifiedHeads :
    Needle.head (edited a b i j) 1 (schedule a b i j 1)=(a ^^ i) ∧
    Needle.head (edited a b i j) 2 (schedule a b i j 2)=(b ^^ j) := by
  rw [firstStamp,secondStamp]
  exact ⟨(replay a b i j).2.2.2.1,(replay a b i j).2.2.2.2.2⟩

end Rule30.QueueVeto.Swell
