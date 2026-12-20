import Rule30.TrackSpoolSpindleAxleDialStreamSource
import Rule30.TrackSpoolSpindleAxleDialFixed

/-!
The unbounded command stream and the original eight-phase source are
on one ordinary row. The source provides the first state. Its later
commands are not fed by this stream.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Stream
open Ruler (frame)
open Bank (probe eastSize)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 1250000
set_option maxRecDepth 6500
set_option Elab.async false

def system (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) (s : Schedule) :=
  row (canonical P r D a w) (date P r D.width) s
def ordinary (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) (s : Schedule) :=
  view (system P r D a w s) (-edge P r D.width)

variable {P w : Word} {r a q n k : Nat} {D : Reel.Plan} {s : Schedule}

theorem pre {i : Int} (l : edge P r D.width≤i) :
    ordinary P r D a w s i=board P r D a w i := by
  rw [ordinary,view,system,same _ _ _ _ (by
    have p := Bank.distances (date P r D.width) 0;unfold port;omega),canonical,view]
  congr 1
  omega

theorem reel (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word)
    (s : Schedule) : Tap.Bank (ordinary P r D a w s) P r D a w := by
  intro i b e
  have g := Axle.installed P r D a w i b e
  have p : -8≤Tap.port P r D.width a i := by
    rw [Tap.port]
    split
    · omega
    unfold Reel.atLane
    have := Int.mul_nonneg (show 0≤(↑(Reel.pitch P r D.width):Int) by omega)
      (show 0≤(↑i:Int) by omega)
    omega
  constructor
  · intro t l
    rw [pre (by unfold edge Axle.line;omega)]
    exact g.1 _ l
  intro t l
  have z : t<Reel.span P r D.width := by
    rw [Reel.size,D.size] at l
    exact l
  rw [pre (by unfold edge Axle.line;omega)]
  exact g.2 _ l

def seed (P w : Word) (f : Reel.Mask) (j : Nat) (s : Schedule) :=
  system P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (Tap.position w j) w s
def snapshot (P w : Word) (f : Reel.Mask) (j : Nat) (s : Schedule) (i : Nat) :=
  let r := Pass.depth w
  let a := Tap.position w j
  Tap.observe P (ordinary P r (Reel.echo P r f) a w s) r a w.length i
def Physical (P w : Word) (f : Reel.Mask) (j : Nat) (s : Schedule) :=
  let r := Pass.depth w
  let m := P.length+1
  let T := date P r m
  let L := eastSize P w r m
  let b := Tap.signal w j
  let x := seed P w f j s
  Pulse.Blank x L ∧ Driven x T (Reel.tick r 0) L (probe P r m 0) s b ∧
    (∀k n,(∀i,k≤i → s (i+n)=s i) → ∀i,i<atRecord T k → x (i-↑(Dial.width n))=x i) ∧
    (s=rotor → Forever x T L b)
def Full (P w : Word) (f : Reel.Mask) (j : Nat) (s : Schedule) :=
  (∀i,i≤Reel.limit w → snapshot P w f j s i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
    Physical P w f j s

theorem physical (g : P[0]?=some true) (w : Word) (f : Reel.Mask)
    (j : Nat) (s : Schedule) : Physical P w f j s := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  obtain ⟨l,o⟩ := Tap.accepted w j
  have h := Bank.selected (D:=D) (w:=w) l o g
  refine ⟨?_,driven h s,fun _ _ p=>periodic p _ _,?_⟩
  · have e := (exterior (D:=D) (w:=w) a l o g).2
    intro i p
    exact ((same (canonical P r D a w) (date P r D.width) s) i (by
      have := Bank.distances (date P r D.width) 0
      unfold port;omega)).trans (e i p)
  intro q
  subst s
  exact forever h.boot

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : Schedule) : Full P w f j s := by
  refine ⟨?_,physical g w f j s⟩
  intro i l
  exact ((reel P (Pass.depth w) (Reel.echo P (Pass.depth w) f)
    (Tap.position w j) w s).same l).trans (Reel.through P f h l)

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {u : List α}
    (g : Track.Ready c u) (e : Forecast.Front a c u w)
    (f : Reel.Mask) (x : α) (s : Schedule) :
    let j := Forecast.address a x
    Full (a.program c) w f j s ∧ (Tap.signal w j=true ↔ (Track.step c u)[0]?=some x) := by
  have h := (Forecast.projection a c ne g e).1
  exact ⟨complete (Herald.starts a c) h f _ s,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g e x)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Stream
