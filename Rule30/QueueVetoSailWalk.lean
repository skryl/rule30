import Rule30.QueueVetoSailOpen

/-! The actual compact reader follows the changed cyclic tag
configuration for every live step. The post-contact rank key is
used only to prove the invariant, including the order of reads. -/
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

def Ready (n : Nat) :=
  u.stamp (2+n)=Needle.book (u.model 0) (2+n) (u.tape n) ∧
  u.epoch≤(u.stamp (2+n)).date

theorem readyZero : u.Ready 0 := by
  refine ⟨u.opening,?_⟩
  rw [Nat.add_zero,u.secondStamp];exact Nat.le_refl _

theorem consistent {n : Nat} (h : u.Ready n) :
    Needle.head u.view (2+n) (u.stamp (2+n))=
      Needle.head u.model (2+n) (u.stamp (2+n)) := by
  cases n with
  | zero =>
    rw [Nat.add_zero,u.generated.2,u.opening]
    exact (Needle.read (b:=u.q) (w:=if u.p then [false] else []) (u.counts _)).symm
  | succ n => exact u.physical (by omega) h.2

theorem link (k : Nat) (z : Stamp)
    (e : Needle.head u.view k z=Needle.head u.model k z)
    (g : 3≤z.extent)
    (l : u.epoch≤Needle.due k (z.extent+(Needle.write u.program u.model k z).length)) :
    Needle.advance u.program u.view k z=Needle.advance u.program u.model k z := by
  have q : Needle.write u.program u.view k z=Needle.write u.program u.model k z :=
    congrArg (Veil.issue u.program k) e
  rw [Needle.advance,Needle.advance,q]
  rw [Needle.pack_eq _ _ (N:=u.model _) (fun i t _ => u.physical (Nat.le_trans g t) l)]

theorem transition {n : Nat} (h : u.Ready n) (l : u.tape n≠[]) :
    u.Ready (n+1) ∧
    (let t := Needle.due (2+n) (u.stamp (2+(n+1))).extent
     (u.stamp (2+n)).date<t ∧ t<(u.stamp (2+(n+1))).date) := by
  obtain ⟨b,w,v⟩ := List.exists_cons_of_ne_nil l
  let k := 2+n
  let y := Veil.issue u.program k b
  let e := k+1+(w++y).length
  have f := u.consistent h
  have r : u.stamp k=Needle.book (u.model 0) k (b::w) := by rw [←v];exact h.1
  have c := Needle.chronological (u.model 0) k b w y
  have g : 3≤(u.stamp k).extent := by rw [r,Needle.book];dsimp only;rw [List.length_cons];unfold k;omega
  have q : u.epoch≤Needle.due k e := by
    have d : u.epoch≤(u.stamp k).date := h.2
    rw [r] at d
    exact Nat.le_trans d (Nat.le_of_lt c.1)
  have z : (u.stamp k).extent+(Needle.write u.program u.model k (u.stamp k)).length=e := by
    rw [r,Needle.write,Needle.read (u.counts _)]
    change k+(b::w).length+y.length=e
    rw [List.length_cons]
    unfold e
    rw [List.length_append]
    omega
  have m : u.stamp (k+1)=Needle.book (u.model 0) (k+1) (w++y) := by
    change Needle.advance u.program u.view k (u.stamp k)=_
    rw [u.link k (u.stamp k) f g (by rw [z];exact q),r]
    exact Needle.next u.program (u.counts _)
  constructor
  · unfold Ready
    rw [u.update v,show 2+(n+1)=k+1 by rfl,m]
    exact ⟨rfl,Nat.le_trans q (Nat.le_of_lt c.2)⟩
  change (u.stamp k).date<Needle.due k (u.stamp (k+1)).extent ∧
    Needle.due k (u.stamp (k+1)).extent<(u.stamp (k+1)).date
  rw [r,m]
  exact c

theorem ready (n : Nat) (l : ∀i<n,u.tape i≠[]) : u.Ready n := by
  induction n with
  | zero => exact u.readyZero
  | succ n ih => exact (u.transition (ih (fun i k => l i (by omega))) (l n (by omega))).1

theorem heads (n : Nat) (g : u.tape n≠[]) :
    Needle.head u.view (2+n) (u.stamp (2+n))=(u.tape n).head?.getD false := by
  have q := u.ready n (u.earlier n g)
  obtain ⟨b,w,e⟩ := List.exists_cons_of_ne_nil g
  rw [u.consistent q,q.1,e]
  exact Needle.read (u.counts _)

theorem writes (n : Nat) (g : u.tape n≠[]) :
    Needle.write u.program u.view (2+n) (u.stamp (2+n))=
      Veil.issue u.program (2+n) ((u.tape n).head?.getD false) :=
  congrArg _ (u.heads n g)

theorem order (n : Nat) (g : u.tape n≠[]) :
    let t := Needle.due (2+n) (u.stamp (2+(n+1))).extent
    (u.stamp (2+n)).date<t ∧ t<(u.stamp (2+(n+1))).date :=
  (u.transition (u.ready n (u.earlier n g)) g).2

end Job

end Rule30.QueueVeto.Sail
