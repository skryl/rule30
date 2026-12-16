import Rule30.DoubleRelayReelStationRefrainPeriod

/-! The pair of generated 0110 words reappears on eight sites of every
successful Refrain pass, with a common width-41 neighborhood. The
exterior to the east need not be initialized or periodic. -/
namespace Rule30.DoubleRelay.Reel.Station.Joint
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Rule30.Packet (Has evolve)
open Plan.Packed (pack pack_lt pack_bit join)
open Siren (controls tail spinSafe)
open Refrain (flow window)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

def supply (y : Row) := Holly.batch (controls 8) (tail y)
def strip := 1812516487175
def children (x : Row) := window x (-74) 8

private def size (a : Bool) := if a then 15 else 14
private def introBits (a : Bool) := if a then 5251 else 11907
private def path (a : Bool) := Stride.parse (if a then "331133333" else "131333333")
private def choose (n : Nat) := (0x292828a8292829a8292828a8282828a8 : Nat).testBit n
private def spins := List.replicate 10 327684
private def plan (a : Bool) : Two.Feedback.Control.Dense.Steps :=
  if a then
    [(15,"13333"),(15,"31333"),(15,"31333"),(16,"31333"),(17,"13333"),
     (17,"13333"),(20,"33133"),(23,"13333"),(23,"13333"),(24,"33331")]
  else
    [(15,"31333"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),
     (22,"13333"),(23,"13333"),(21,"13333"),(23,"13333"),(24,"33331")]

private theorem active : Stride.checkSteps 11907 14 43
    (join 1 35 798151318 (Feed.row high true)) (Stride.parse "333331313")=true :=
  by decide +kernel

private theorem steady : ∀j : Fin 128, let a := choose j.val
    Stride.checkSteps (introBits a) (size a) 50
      (join 1 43 (join 1 35 798151318 (Feed.row (false,true) false)) j.val) (path a)=true :=
  by decide +kernel

private theorem tested (a : Bool) :
    Ivy.Bud.check 24 10158192 spins (plan a) (size a) (introBits a)=true := by
  cases a <;> decide +kernel

variable {x y : Row} {b h : Bool} {i : Nat}

private theorem fresh (g : Prepared x y (b,true) b h) :
    ∃a,Stored (Fir.view (run x 23) (-12)) (route h y) (size a) (introBits a) := by
  have d := (Refrain.key g).append g.data
  cases b
  · let v (j : Nat) := x (8+j)
    have w : Has x 8 7 (pack v 7) := by intro j l; simp [pack_bit,v,l]
    have t := Stride.sound (d.append w) (steady ⟨_,pack_lt v 7⟩)
    have e (a : Bool) : Stride.elapsed (path a)=23 := by cases a <;> rfl
    rw [e] at t
    refine ⟨choose (pack v 7),g.send.base,?_⟩
    intro j l
    rw [t j l,Fir.view]
    congr 1
    omega
  have t := Stride.sound d active
  rw [show Stride.elapsed (Stride.parse "333331313")=23 by rfl] at t
  refine ⟨false,g.send.base,?_⟩
  intro j l
  rw [show introBits false=11907 by rfl,t j l,Fir.view]
  congr 1
  omega

theorem common (g : Prepared x y (b,true) b h) :
    Stored (Fir.view (run x 153) (-72)) (supply (landing h y)) 24 10158192 := by
  obtain ⟨a,v⟩ := fresh g
  have safe : spins.all Holly.guard=true := by simp [spins,spinSafe]
  have w := Holly.route (y:=supply (landing h y)) safe v (tested a)
  have e : Recurrent.frame (Fir.view (run x 23) (-12)) spins.length=
      Fir.view (run x 153) (-72) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,Fir.view,Fir.view,show spins.length=10 by rfl]
    congr 1
    omega
  rwa [e] at w

theorem raw (g : Prepared x y (b,true) b h) : Has (run x 154) (-90) 41 strip := by
  have a := common g
  have w : Has (Fir.view (run x 153) (-72)) (-19) 19 327684 :=
    (Routing.Op.readied (Holly.shielded spinSafe)
      (y:=Holly.batch (controls 7) (tail (landing h y))) a.base).1
  have d := ((w.append a.word).after (m:=41) 1 (by decide)).replace
    (m:=41) (b:=strip) (by decide) (by decide +kernel)
  rw [Fir.view_run,←run_add] at d
  intro j l
  rw [d j l,Fir.view]
  congr 1
  omega

theorem literal (g : Prepared x y (b,true) b h) :
    children (run x 154)=[false,true,true,false,false,true,true,false] :=
  Refrain.part (m:=8) (raw g) 16 (by decide)

theorem pass (g : Live x flow 0 idle true) (k : Nat) :
    ∃a,Live (run x (period*(k+1))) flow (k+1) (a,true) a := by
  induction k with
  | zero => exact ⟨true,Refrain.firstReturn g⟩
  | succ k ih =>
    obtain ⟨a,w⟩ := ih
    rw [Nat.mul_succ,run_add]
    have q := w.next
    rw [show flow (k+1)=false by simp [flow]] at q
    exact ⟨false,by cases a <;> exact q⟩

theorem repeated (g : Live x flow 0 idle true) (k : Nat) :
    children (run x (period*(k+1)+154))=Refrain.ready x := by
  obtain ⟨_,v⟩ := pass g k
  rw [run_add,literal v.ready,(Refrain.words g).2.2.2.2]
  rfl

end Rule30.DoubleRelay.Reel.Station.Joint
