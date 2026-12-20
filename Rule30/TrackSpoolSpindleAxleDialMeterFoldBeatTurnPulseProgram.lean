import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseStock
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnFixed

/-!
With the two-record sense program, the generated next-letter
mark controls a real signed operation on the already live register.
It is reread at the following visit in the enabled case.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Guard (startTime sense)
open LampStop.Borrow.Toggle hiding Word
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option Elab.async false

def build (P m : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (w : Row) (p x y : Bool) :=
  patch (Stock.build P m f j u w x y) p
def Ready (P m : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (w : Row) (p x y : Bool) :=
  Link (build P m f j u w p x y) (Meter.origin P m f j) w (Stock.extent P m) (startTime P m)
    u (Tap.signal m j) p x y
def Full (P m : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (w : Row) (p x y : Bool) :=
  let r := Pass.depth m
  let a := P.length+1
  let z := Stock.copy (build P m f j u w p x y) (startTime P m) u.length
  Ready P m f j u w p x y ∧
  (∀i,i≤Reel.limit m → Tap.observe P (view z (-Axle.edge P r a)) r (Tap.position m j) m.length i=
    iterateSource CTS.next (Switch.source P m) (Code.elapsed (Switch.source P m) i)) ∧
  frame z (Reel.tick r 0) (Bank.probe P r a 0+6)=Tap.signal m j

variable {P m : Word} {k : Nat} {u : ListOf} {z w s : Row} {T : Nat} {e : Int} {b x y : Bool}

theorem prepare (g : P[0]?=some true) (m : Word) (f : Reel.Mask) (j : Nat)
    (a : safe u) (w : Row) (p x y : Bool) : Ready P m f j u w p x y := by
  let D := Reel.echo P (Pass.depth m) f
  obtain ⟨q,o⟩ := Tap.accepted m j
  have t := Bank.selected (D:=D) (w:=m) q o g
  have v := (Axle.exterior (D:=D) (w:=m) (Tap.position m j) q o g).2
  exact linked v (by omega) t.boot (a _) w p x y

theorem complete (g : P[0]?=some true) (h : m.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (a : safe u) (w : Row) (p x y : Bool) : Full P m f j u w p x y := by
  let D := Reel.echo P (Pass.depth m) f
  obtain ⟨q,o⟩ := Tap.accepted m j
  have t := Bank.selected (D:=D) (w:=m) q o g
  have r := prepare g m f j a w p x y
  have f0 := Link.keeps r
  refine ⟨r,?_,?_⟩
  · intro i z
    exact ((Meter.preserve (D:=D) f0).same z).trans (Reel.through P f h z)
  have l0 : 0≤Bank.probe P (Pass.depth m) D.width 0+6 := by have := t.place;omega
  exact (f0.front _ _ l0).trans t.raw

def stepBy (x y : Bool) := if x=y then 1 else 3
def prior (x y : Bool) (k : Nat) := ((init true x y).value+stepBy x y*k)%4

theorem counter (x y : Bool) (k : Nat) :
    let u := exec (init true x y) k
    u.dir=(x==y) ∧ u.value=prior x y k := by
  induction k with
  | zero => cases x <;> cases y <;> decide
  | succ k ih =>
    obtain ⟨g,q⟩ := ih
    have h : (exec (init true x y) k).en=true := enabled _ _
    rw [exec]
    dsimp only
    obtain ⟨r,_,a⟩ := count (exec (init true x y) k)
    refine ⟨(a h).trans g,?_⟩
    rw [r,q,amount,h,g,prior,prior,Nat.mul_succ]
    cases x <;> cases y <;> simp [stepBy] <;> omega

def Update (s : Row) (k : Nat) (b x y : Bool) :=
  pin s k=b ∧ read (poll s k) (site k)=prior x y k ∧
  out s k=(prior x y k+if b then stepBy x y else 0)%4 ∧
  (b=true → out s k=read (poll s (k+1)) (site (k+1)))

theorem Link.update (h : Link s z w e T sense b true x y) :
    Update s (Stock.polls T sense.length) b x y := by
  let a := Stock.polls T sense.length
  have f : (true ^^ test sense b)=b := by cases b <;> decide
  obtain ⟨r,d⟩ := h.write
  obtain ⟨c,q⟩ := counter x y (Stock.polls T sense.length)
  rw [f,c,q] at d
  refine ⟨h.enable.trans f,r.trans q,?_,?_⟩
  · simpa only [stepBy,beq_iff_eq] using d
  intro l
  have v : 0<(Meter.count sense b).toNat := by rw [l];decide
  exact (h.run.reread (k:=a) (by unfold a;omega)).2.2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
