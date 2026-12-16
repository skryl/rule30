import Rule30.QueueVetoSailClock

/-! The parser reaches both generated bits using only its local
ranks and one mask from the original bank. The entire post-edit
configuration at the second read has the expected timestamp. -/
namespace Rule30.QueueVeto.Sail
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)
open HiddenTile.Ivy.Fifo (cursor table)

namespace Job

variable (u : Job)

theorem close {t k : Nat} (h : t≤64) (l : k<3) :
    u.view t k=Swell.edited u.a u.b u.i u.j t k := by
  have r : Swell.rank u.a u.b k≤38 := by
    rw [show Swell.rank u.a u.b k=6+↑(Swell.offset k) from Swell.taps _ _ ⟨k,by omega⟩]
    unfold Swell.offset;split <;> omega
  rw [view,rank,if_pos l]
  exact Surf.cone (Surf.west u.a u.b u.w) _ _ _ (by omega)

theorem mask3 : u.view 48 3=false := by
  rw [u.bank (by decide) (by unfold Surf.extent;omega),Surf.large _ _ _ (by decide)]
  have e := (Surf.counts u.a u.b u.w 4 3 (by decide) 48 (by decide)).1
  rw [e]
  exact Surf.boot u.a u.b u.w 3

theorem checks :
    u.view 0 0=true ∧ u.view 8 1=u.a ∧ u.view 8 2=u.b ∧
    u.view 16 1=u.p ∧ u.view 48 3=false ∧ u.view u.epoch 2=u.q := by
  rw [u.close (by decide) (by decide),u.close (by decide) (by decide),
    u.close (by decide) (by decide),u.close (by decide) (by decide),
    u.mask3,u.close u.bound.2 (by decide)]
  exact ⟨(Swell.replay u.a u.b u.i u.j).1,(Swell.replay u.a u.b u.i u.j).2.1,
    (Swell.replay u.a u.b u.i u.j).2.2.1,(Swell.replay u.a u.b u.i u.j).2.2.2.1,
    rfl,(Swell.replay u.a u.b u.i u.j).2.2.2.2.2⟩

theorem firstStamp : u.stamp 1=⟨3,16⟩ := by
  obtain ⟨h0,h1,h2,_⟩ := u.checks
  change Needle.advance u.program u.view 0 ⟨1,0⟩=_
  rw [Needle.advance,Needle.write,Needle.head,h0]
  change (⟨3,16+(0+Needle.pack (u.view 8) 1 [u.a,u.b])⟩ : Stamp)=_
  rw [Needle.pack,Needle.pack,show 1+1=2 by decide,h1,h2,if_pos rfl,if_pos rfl]
  rfl

theorem secondStamp : u.stamp 2=⟨if u.p then 4 else 3,u.epoch⟩ := by
  obtain ⟨_,_,_,h3,h4,_⟩ := u.checks
  change Needle.advance u.program u.view 1 (u.stamp 1)=_
  rw [firstStamp,Needle.advance,Needle.write,Needle.head,h3,epoch]
  cases u.p with
  | false => rfl
  | true =>
    change (⟨4,64+(0+Needle.pack (u.view 48) 3 [false])⟩ : Stamp)=_
    rw [Needle.pack,h4,if_pos rfl]
    rfl

theorem generated :
    Needle.head u.view 1 (u.stamp 1)=u.p ∧ Needle.head u.view 2 (u.stamp 2)=u.q := by
  rw [firstStamp,secondStamp]
  exact ⟨u.checks.2.2.2.1,u.checks.2.2.2.2.2⟩

theorem opening :
    u.stamp 2=Needle.book (u.model 0) 2 (u.tape 0) := by
  have e : u.tape 0=u.q::(if u.p then [false] else []) := rfl
  rw [u.secondStamp,e,epoch,Needle.book,Needle.pack,u.secondBit,if_pos rfl]
  cases u.p with
  | false => rfl
  | true =>
    change (⟨4,64⟩ : Stamp)=⟨4,64+(0+Needle.pack (u.model 0) 3 [false])⟩
    rw [Needle.pack,u.gate,if_pos rfl]
    rfl

end Job

end Rule30.QueueVeto.Sail
