import Rule30.QueueVetoLastWait

/-! An authenticated launch sequence from the existing physical
Binary move relation. The two-tap condition itself reads no
program phase or data-dependent width. Move still authenticates
the entire preceding path. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192
open Queue.Fast (shape)
open Queue.Binary (Loaded Move)

def Route (p : Program) (c : Clock) : Nat → Nat → Prop
  | 0,t => t=0
  | j+1,t => ∃ u d,Route p c j u ∧ Move c (shape (expand p)) (c.row u) d ∧ t=u+d

variable {c : Clock} {w : Word} {p : Program}
    (g : Loaded c (expand p)) (e : c.E=age 0 (input w))
include g e

theorem route (j t : Nat) :
    Route p c j t ↔ live (expand p) (input w) j ∧ t=tick p w j := by
  induction j generalizing t with
  | zero =>
    rw [Route,tick,Queue.Binary.elapsed,
      show (state (expand p) (input w) 0).tape=input w from rfl,Nat.sub_self]
    exact ⟨fun h => ⟨fun _ l => (Nat.not_lt_zero _ l).elim,h⟩,And.right⟩
  | succ j ih =>
    rw [Route]
    constructor
    · rintro ⟨u,d,h,v,rfl⟩
      obtain ⟨a,rfl⟩ := (ih u).mp h
      have f : Queue.Binary.State c (path p w j) (tick p w j) :=
        ⟨j,Queue.Binary.reaches e a⟩
      have l := running (p:=expand p) (w:=input w) (i:=j)
        ((Queue.Binary.transition c g f).1.mp ⟨d,v⟩)
      obtain ⟨_,_,r,_,z,b,_⟩ := Queue.Binary.move g e l
      rw [(z _).mp v]
      exact ⟨l,b⟩
    rintro ⟨l,rfl⟩
    obtain ⟨_,_,r,_,z,b,_⟩ := Queue.Binary.move g e l
    exact ⟨_,r,(ih _).mpr ⟨fun i a => l i (by omega),rfl⟩,(z r).mpr rfl,b.symm⟩

theorem recognized {j t : Nat} (a : Route p c j t) (s : Nat) :
    compareAt c j t s ↔ Final (path p w j) := by
  obtain ⟨l,rfl⟩ := (route g e j t).mp a
  exact (delayed (Queue.Binary.reaches e l).2.1 s).trans
    ((shaped p w j).exact.1.trans (shaped p w j).exact.2)

theorem transition {j t : Nat} (a : Route p c j t) (s : Nat) :
    compareAt c j t s ↔
      (∃u,Route p c (j+1) u) ∧ ¬∃v,Route p c (j+2) v := by
  rw [recognized g e a s]
  constructor
  · rintro ⟨h,d⟩
    refine ⟨⟨_,(route g e _ _).mpr ⟨running (p:=expand p) (w:=input w) (i:=j) h,rfl⟩⟩,?_⟩
    rintro ⟨v,hv⟩
    exact ((route g e _ _).mp hv).1 (j+1) (by omega) (by
      change halted (path p w (j+1))
      rwa [path_next])
  rintro ⟨⟨u,hu⟩,v⟩
  refine ⟨((route g e _ _).mp hu).1 _ (by omega),?_⟩
  rw [←path_next]
  exact Classical.byContradiction fun q => v ⟨_,(route g e _ _).mpr
    ⟨running (p:=expand p) (w:=input w) (i:=j+1) q,rfl⟩⟩

theorem detect (s : Nat) :
    Halts next halted (initial p w) ↔ ∃j t,Route p c j t ∧ compareAt c j t s := by
  rw [←eventually (p:=p) e]
  constructor
  · rintro ⟨j,l,d⟩
    have a := (route g e j _).mpr ⟨l,rfl⟩
    exact ⟨_,_,a,(recognized g e a s).mpr ((command e l).mp d)⟩
  rintro ⟨j,t,a,d⟩
  have l := ((route g e _ _).mp a).1
  exact ⟨_,l,(command e l).mpr ((recognized g e a s).mp d)⟩

end Rule30.QueueVeto.Last
