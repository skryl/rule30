import Rule30.QueueVetoSailWalk

/-! Every payload bit is still physically written and reached after
either generated toggle leads to a growing trajectory. No bank
address changes, even on an altered orbit. -/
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

theorem pending {n i : Nat} {v : Bool} (h : (u.tape n)[i]?=some v) :
    (u.tape (n+i)).head?=some v := by
  induction i generalizing n with
  | zero =>
    cases e : u.tape n with
    | nil => rw [e] at h;contradiction
    | cons d w => rw [Nat.add_zero,e];rw [e] at h;exact h
  | succ i ih =>
    cases e : u.tape n with
    | nil => rw [e] at h;contradiction
    | cons d w =>
      rw [e,List.getElem?_cons_succ] at h
      have q : i<w.length := (List.getElem?_eq_some_iff.mp h).choose
      rw [show n+(i+1)=n+1+i by omega]
      apply ih
      rw [u.update e,List.getElem?_append_left q,h]

theorem third (h : u.halt=false) : u.tape 1=[true] := by
  have f : u.p=false ∧ u.q=true := by
    unfold halt answer at h
    simpa using h
  have t : u.tape 0=u.q::(if u.p then [false] else []) := rfl
  rw [f.1,f.2] at t
  exact u.update (n:=0) (b:=true) (w:=[]) t

theorem fourth (h : u.halt=false) : u.tape 2=Surf.app u.w := u.update (u.third h)

theorem emitted (h : u.halt=false) :
    Needle.write u.program u.view 3 (u.stamp 3)=Surf.app u.w := by
  have g := u.writes 1 (u.live h 1)
  rw [u.third h] at g
  exact g

theorem length (h : u.halt=false) : (u.stamp 4).extent=Surf.extent u.w := by
  have g := (u.ready 2 (fun i _ => u.live h i)).1
  rw [u.fourth h] at g
  change (u.stamp (2+2)).extent=_
  rw [g,Needle.book]
  dsimp only
  rw [Surf.extent,Surf.app,List.length_cons,List.length_cons]
  omega

def readTime (r : Nat) := (u.stamp (Surf.slot r)).date

theorem increased (h : u.halt=false) {m n : Nat} (g : m≤n) :
    (u.stamp (2+m)).date≤(u.stamp (2+n)).date := by
  induction g with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    have z := u.order n (u.live h n)
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_trans z.1 z.2))

theorem margin (h : u.halt=false) (r : Nat) :
    Surf.writeTime u.w+2^(Surf.extent u.w)≤u.readTime r := by
  have g := u.increased h (m:=2) (n:=4+r) (by omega)
  have d : Needle.base 4 (u.stamp 4).extent≤(u.stamp 4).date := by
    have q : u.stamp 4=Needle.book (u.model 0) 4 (u.tape 2) :=
      (u.ready 2 (fun i _ => u.live h i)).1
    rw [q,Needle.book]
    exact Nat.le_add_right ..
  rw [u.length h,Needle.base] at d
  unfold readTime Surf.slot Surf.writeTime Needle.due
  rw [show 6+r=2+(4+r) by omega]
  exact Nat.le_trans (by omega : (2*3+1)*2^(Surf.extent u.w)+2^(Surf.extent u.w)≤
    (u.stamp 4).date) g

theorem read {r : Nat} {v : Bool} (z : (Surf.body u.w)[r]?=some v)
    (h : u.halt=false) : u.view (u.readTime r) (Surf.slot r)=v := by
  have f : (u.tape 2)[2+r]?=some v := by
    rw [u.fourth h,Surf.app,show 2+r=r+1+1 by omega,
      List.getElem?_cons_succ,List.getElem?_cons_succ,z]
  have g := u.heads (2+(2+r)) (u.live h _)
  rw [u.pending f] at g
  rw [readTime,Surf.slot,show 6+r=2+(2+(2+r)) by omega]
  exact g

theorem stored {j : Nat} {v : Bool} (z : u.w[j]?=some v) (h : u.halt=false) :
    let r := Surf.rawIndex j
    let k := Surf.slot r
    u.rank k=Surf.rank u.a u.b u.w k ∧
    u.view 0 k=v ∧ u.view (Surf.writeTime u.w) k=v ∧
    Surf.writeTime u.w+2^(Surf.extent u.w)≤u.readTime r ∧
    u.view (u.readTime r) k=v := by
  have f := Surf.rawSymbol z
  have g := Nat.le_of_lt (Surf.stated u.w f)
  have l : 3≤Surf.slot (Surf.rawIndex j) := by unfold Surf.slot;omega
  exact ⟨u.retained g,(u.bank l g _).trans (Surf.present _ _ _ f),
    (u.bank l g _).trans (Surf.mask _ _ _ f),u.margin h _,u.read f h⟩

end Job

end Rule30.QueueVeto.Sail
