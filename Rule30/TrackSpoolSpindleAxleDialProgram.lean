import Rule30.TrackSpoolSpindleAxleDialSource

/-!
On every valid frame the same initial row carries the current
eight-phase command, the emitted next-letter bit, the repeated
bank, and the stationary all-time detector for its terminal state.
One program word is supplied per boundary.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Bank (Entry eval probe eastSize)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 950000
set_option maxRecDepth 6200
set_option Elab.async false

def system (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) (v : List Entry) (n : Nat) :=
  receiver (canonical P r D a w) (date P r D.width) v n
def ordinary (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) (v : List Entry) (n : Nat) :=
  view (layout (canonical P r D a w) (date P r D.width) v n) (-edge P r D.width)

variable {P w : Word} {r a q n : Nat} {D : Reel.Plan} {v : List Entry}

theorem same {i : Int} (l : edge P r D.width≤i) :
    ordinary P r D a w v n i=board P r D a w i := by
  rw [ordinary,view,east _ _ _ _ _ (by
    have p := ordered (date P r D.width) v.length;omega),
    plant,if_neg (by have := Bank.distances (date P r D.width) 0;unfold port;omega),canonical,view]
  congr 1
  omega

theorem reel (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word)
    (v : List Entry) (n : Nat) : Tap.Bank (ordinary P r D a w v n) P r D a w := by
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
  · intro k l
    rw [same (by unfold edge Axle.line;omega)]
    exact g.1 _ l
  intro k l
  have z : k<Reel.span P r D.width := by
    rw [Reel.size,D.size] at l
    exact l
  rw [same (by unfold edge Axle.line;omega)]
  exact g.2 _ l

def boardSeed (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) :=
  system P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (Tap.position w j) w v n
def snapshot (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n i : Nat) :=
  let r := Pass.depth w
  let a := Tap.position w j
  Tap.observe P (ordinary P r (Reel.echo P r f) a w v n) r a w.length i
def Executes (x : Row) (T u L : Nat) (z : Int) (b : Bool) (v : List Entry) (n : Nat) :=
  let m := v.length
  let y := view x (-offset T m n)
  Bank.Input x u (z+6+↑u-offset T m n) b v ∧
    Repeats (frame y (beginAt T)) (register T) L b v ∧
    (∀d,Repeats (frame (Reel.change (frame y u) z d) (beginAt T-u)) (register T) L d v) ∧
    ∀p e w,v=p++e::w →
      let j := atRecord T p.length
      y (datum j)=e.2 ∧
      Retained (frame y (dateAt T p.length)) j L (eval p b) e w ∧
      Control x (epoch T p.length) (location T m n p.length) (eval p b) e w
def Physical (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) :=
  let r := Pass.depth w
  let m := P.length+1
  Executes (boardSeed P w f j v n) (date P r m) (Reel.tick r 0)
    (eastSize P w r m) (probe P r m 0) (Tap.signal w j) v n
def Full (P w : Word) (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) :=
  (∀i,i≤Reel.limit w → snapshot P w f j v n i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
    Physical P w f j v n

variable {P w : Word} {k : Nat}

theorem physical (g : P[0]?=some true) (w : Word) (f : Reel.Mask)
    (j : Nat) (v : List Entry) (n : Nat) : Physical P w f j v n := by
  obtain ⟨l,o⟩ := Tap.accepted w j
  have h := Bank.selected (D:=Reel.echo P (Pass.depth w) f) (w:=w) l o g
  refine ⟨input h v n,every h.boot v n,inputMemory h v n,?_⟩
  intro p e r t
  subst v
  exact ⟨shownAt _ _ _ _ _ _,memory h.boot n p e r,alarm h.boot p e r n⟩

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (v : List Entry) (n : Nat) : Full P w f j v n := by
  refine ⟨?_,physical g w f j v n⟩
  intro i l
  exact ((reel P (Pass.depth w) (Reel.echo P (Pass.depth w) f)
    (Tap.position w j) w v n).same l).trans (Reel.through P f h l)

theorem query (g : P[0]?=some true) (w : Word) (f : Reel.Mask) (j : Nat)
    (v : List Entry) (n : Nat) :
    Station.reports (boardSeed P w f j v n) ↔ eval v (Tap.signal w j)=true :=
  (physical g w f j v n).1.2.1

theorem next {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {u : List α}
    (g : Track.Ready c u) (e : Forecast.Front a c u w)
    (f : Reel.Mask) (x : α) (v : List Entry) (n : Nat) :
    let j := Forecast.address a x
    Full (a.program c) w f j v n ∧
    (Tap.signal w j=true ↔ (Track.step c u)[0]?=some x) ∧
    (Station.reports (boardSeed (a.program c) w f j v n) ↔ eval v (Tap.signal w j)=true) := by
  have h := (Forecast.projection a c ne g e).1
  exact ⟨complete (Herald.starts a c) h f _ v n,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g e x),query (Herald.starts a c) _ _ _ _ _⟩

end Rule30.TrackSpool.Spindle.Axle.Dial
