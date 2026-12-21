import Rule30.TrackSpoolSpindlePortalShadeLatchRotorDrive
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedBuffer
import Rule30.BobbinRelayRailTwinQuartetPinSchedule

/-!
From arithmetic input through the eight-state processor into a
stream of independent operands. The initial patch is a literal
concatenation. Its left half is independent of the first computation.
Its right half is independent of every subsequent command bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed
open RingScan Carry Shadow.Control Counter Growth
open Quartet (AtLabel selector)
open Quartet.Stream (deck put prepend)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 5100

abbrev Cards := Quartet.Stream.Program
def programs (c : Bool) (f : Cards) := put Quartet.Port.enter (prepend (selector c) f)
def blocks (m : Nat) (g : List Control.Act) := Buffer.size (time m g)
def start (m : Nat) (g : List Control.Act) := Buffer.cut (ray m g) (time m g)
def raw (c : Bool) (f : Cards) := deck (programs c f) 0 4
def row (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (c : Bool) (f : Cards) :=
  Rec.concat (tape z b g a) (start z.length g) (raw c f)
def tick (m : Nat) (g : List Control.Act) := time m g+495*blocks m g+887
def position (m : Nat) (g : List Control.Act) := start m g+1201
def count (m : Nat) (g : List Control.Act) (v : Bool) := v.toNat*blocks m g

variable (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (c : Bool) (f : Cards)

theorem divide :
    row z b g a c f=Buffer.splice (tape z b g a) (ray z.length g) (time z.length g)
      (deck (programs c f) 0 0) := by
  rw [Buffer.splice,(phase z.length g).1,Quartet.Stream.phase _ _ _ (by decide)]
  rfl

theorem resume :
    let v := answer z b g a
    AtLabel (steps (row z b g a c f) (tick z.length g)) (position z.length g)
      (count z.length g v) (Quartet.input v c) ∧
    drop (steps (row z b g a c f) (tick z.length g)) (position z.length g)=deck f 0 0 := by
  have r := Buffer.connect (release z b g a) (Quartet.Stream.stable (programs c f) 0)
  rw [←divide,programs,Quartet.Stream.put_slot,Quartet.Stream.preload,Nat.zero_add] at r
  obtain ⟨p,d⟩ := Quartet.Port.start r.2.1 r.2.2
  have q := Quartet.selectAt c p d
  rw [←steps_add,←steps_add,show ∀n:Nat,n+81+1120=n+1201 by intro n;omega,
    show ∀n:Nat,n+48+839=n+887 by intro n;omega] at q
  exact q

theorem layout :
    drop (row z b g a c f) (start z.length g)=raw c f ∧
    drop (row z b g a c f) (position z.length g)=deck f 0 6 := by
  have l := (Quartet.select b c).1
  have t := (Quartet.select b c).2.1
  refine ⟨Rec.tail ..,?_⟩
  rw [position,row,Rec.split,Rec.tail,raw,programs,show 1201=81+1120 by rfl,Rec.split]
  change drop (drop (deck (put Quartet.Port.enter (prepend (selector c) f)) 0 4)
    Quartet.Port.enter.span) 1120=_
  rw [Quartet.Stream.put_after,←l,Quartet.Stream.pre_after _ _ _ (by omega),t]
  rfl

variable (u : Quartet.Positive.Bits)

def machine (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (c : Bool)
    (u : Quartet.Positive.Bits) := row z b g a c (Quartet.Positive.cards u 0)

def rayAt (m : Nat) (g : List Control.Act) (k : Nat) := position m g+2626*k
def tickAt (m : Nat) (g : List Control.Act) (k : Nat) := tick m g+1965*k

theorem initial (k : Nat) :
    drop (machine z b g a c u) (rayAt z.length g k)=Quartet.Positive.stock u k 6 := by
  induction k with
  | zero => exact (layout z b g a c (Quartet.Positive.cards u 0)).2
  | succ k ih =>
    rw [show rayAt z.length g (k+1)=rayAt z.length g k+2626 by unfold rayAt;omega,
      Rec.split,ih,Quartet.Positive.later]

theorem projection (k i : Nat) (l : i<2626) :
    machine z b g a c u (rayAt z.length g k+i) =
    if i=222 ∨ i=225 then u k else Quartet.Positive.block false (fun _=>false) i :=
  (congrFun (initial z b g a c u k) i).trans (Quartet.Positive.constant u k i l)

theorem periodic (k p : Nat) (h : ∀j,k≤j → u (j+p)=u j) :
    ∀i,rayAt z.length g k≤i → machine z b g a c u (i+2626*p)=machine z b g a c u i := by
  intro i l
  let m := (i-position z.length g)/2626
  let r := (i-position z.length g)%2626
  have w : r<2626 := by unfold r;omega
  have e : rayAt z.length g m+r=i := by unfold rayAt at *;unfold m r;omega
  have d : rayAt z.length g (m+p)+r=i+2626*p := by unfold rayAt at *;omega
  have q := projection z b g a c u (m+p) r w
  rw [d,h _ (by unfold rayAt at *;omega),←projection z b g a c u m r w,e] at q
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed
