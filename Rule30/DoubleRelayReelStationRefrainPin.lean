import Rule30.DoubleRelayReelStationRefrain

/-! Each of the two transmitted ones and the next listening cell
has an independent one-site intervention on either launch. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Rule30.Packet (Has)
open Siren (Quad flag controls tail spinSafe)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 30000000

inductive Pin where
  | one
  | two
  | enable
deriving DecidableEq

def Pin.index : Pin → Nat
  | .one => 18
  | .two => 19
  | .enable => 21

def Pin.site (p : Pin) : Int := -45+p.index
def Pin.edit (p : Pin) (x : Row) := Recurrent.toggle (run x 66) p.site
def Pin.word (p : Pin) (b : Bool) := bits b ^^^ (1 <<< p.index)
def Pin.effect (p : Pin) (b : Bool) : Nand.Pair :=
  if p=.enable then (if b then (false,true) else high) else (if b then idle else (false,true))

def Pin.wide (p : Pin) (b : Bool) : Nat :=
  match p with
  | .one => if b then 16 else 12
  | .two => if b then 14 else 12
  | .enable => if b then 16 else 14

def Pin.value (p : Pin) (b : Bool) : Nat :=
  match p with
  | .one => if b then 50800 else 3184
  | .two => if b then 6592 else 192
  | .enable => if b then 8384 else 4448

private def path (p : Pin) (b : Bool) : Two.Feedback.Control.Dense.Steps :=
  match b,p with
  | false,.one =>
    [(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),
     (23,"13333"),(21,"13333"),(23,"13333"),(24,"33331"),(25,"13333"),
     (23,"1331131"),(20,"33313"),(20,"13333"),(22,"13333"),(23,"13333")]
  | false,.two =>
    [(12,"33133"),(11,"33133"),(14,"13333"),(15,"13333"),(14,"31333"),
     (15,"33133"),(16,"13333"),(17,"31333"),(19,"13333"),(17,"13333"),
     (19,"13333"),(20,"13333"),(20,"13333"),(22,"13333"),(23,"13333")]
  | false,.enable =>
    [(15,"13333"),(14,"31333"),(15,"33133"),(16,"13333"),(17,"31333"),
     (19,"13333"),(17,"13333"),(19,"13333"),(20,"13333"),(20,"13333"),
     (22,"13333"),(23,"13333"),(21,"13333"),(23,"13333"),(24,"33331")]
  | true,.one =>
    [(17,"13333"),(18,"13333"),(18,"13333"),(17,"33133"),(16,"13333"),
     (18,"33331"),(20,"31333"),(22,"13333"),(23,"13333"),(21,"13333"),
     (23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131"),(20,"33313")]
  | true,.two =>
    [(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),
     (18,"33331"),(20,"31333"),(22,"13333"),(23,"13333"),(21,"13333"),
     (23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131"),(20,"33313")]
  | true,.enable =>
    [(18,"13333"),(20,"13333"),(19,"13333"),(21,"13333"),(19,"33331"),
     (20,"31333"),(21,"13333"),(23,"13333"),(24,"33331"),(25,"13333"),
     (23,"1331131"),(20,"33313"),(20,"13333"),(22,"13333"),(23,"13333")]

theorem check (p : Pin) (b : Bool) :
    Stride.checkSteps (p.value b) (p.wide b) (length b) (p.word b) (Stride.parse "333")=true := by
  cases p <;> cases b <;> decide +kernel

theorem certified (p : Pin) (b : Bool) :
    Ivy.Bud.check (Nine.length (phase (p.effect b))) (Nine.stem (phase (p.effect b)))
      (controls 14) (path p b) (p.wide b) (p.value b)=true := by
  cases p <;> cases b <;> decide +kernel

variable {x y : Row} {b h : Bool}

theorem Pin.only (p : Pin) (x : Row) (j : Int) : p.edit x j≠run x 66 j ↔ j=p.site :=
  Recurrent.toggle_one _ _ _

theorem touches (g : Prepared x y (true,b) true h) :
    packet (Pin.one.edit x)=(false,false,true,false) ∧
    packet (Pin.two.edit x)=(false,true,false,false) ∧
    packet (Pin.enable.edit x)=flag ∧ listen (Pin.enable.edit x)=(!b) ∧
    listen (Pin.one.edit x)=b ∧ listen (Pin.two.edit x)=b := by
  have a := offer g
  simp only [packet,listen,flag,Prod.mk.injEq] at a
  simp [packet,listen,flag,Pin.edit,Pin.site,Pin.index,Recurrent.toggle,a]

theorem packetAfter (p : Pin) (g : Prepared x y (true,b) true h) :
    Stored (Fir.view (run (p.edit x) 9) (-36)) (supply (landing h y)) (p.wide b) (p.value b) := by
  have a := (Routing.Op.readied (Holly.shielded spinSafe) (y:=supply (landing h y)) (carried g).base).2
  constructor
  · intro j l
    have e : run (Fir.view (run x 62) (-30)) 13 (j+13-19)=supply (landing h y) j := a _ l
    rw [Fir.view_run,←run_add,Fir.view,show -30+(j+13-19)= -36+j by omega] at e
    rw [Fir.view,e.symm,show 62+13=66+9 by rfl,run_add]
    apply light_cone
    intro k _ u
    have v : -27≤p.site := by cases p <;> decide
    exact if_neg (by omega)
  have d : Has (p.edit x) (-45) (length b) (p.word b) := Recurrent.changed (raw g) p.index
  have u := Stride.sound d (check p b)
  intro i l
  rw [u i l,Fir.view,show Stride.elapsed (Stride.parse "333")=9 by rfl]
  congr 1
  omega

theorem reroute (p : Pin) (g : Prepared x y (true,b) true h) :
    Stored (Fir.view (run (p.edit x) 204) (-126)) (tail (landing h y))
      (Nine.length (phase (p.effect b))) (Nine.stem (phase (p.effect b))) := by
  have a := Holly.route (y:=tail (landing h y)) (Siren.guards 14)
    (packetAfter p g) (certified p b)
  have e : Recurrent.frame (Fir.view (run (p.edit x) 9) (-36)) (controls 14).length=
      Fir.view (run (p.edit x) 204) (-126) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,Fir.view,Fir.view,show (controls 14).length=15 by rfl]
    congr 1
    omega
  rwa [e] at a

end Rule30.DoubleRelay.Reel.Station.Refrain
