import Rule30.TrackSpoolSpindleAxleStationCap

/-!
Place the capped receiver to the west of the actual board. In the
layout coordinates of the earlier simulator, the cap leaves every
source lane unchanged, including the generated selected cell.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open Ruler (frame)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200

def origin (P : Word) (r m n : Nat) := edge P r m+point (date P r m) n
def source (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word) :=
  instrument (canonical P r D a w) (date P r D.width) n
def layout (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word) :=
  view (source P r D a n w) (-origin P r D.width n)

theorem aligned (P : Word) (r m : Nat) : Beats (date P r m) :=
  ⟨multiple P r m,by unfold date ticks;omega⟩

variable {P w : Word} {r q a n : Nat} {D : Reel.Plan}

theorem launch (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true) :
    Launch (frame (canonical P r D a w) (date P r D.width))
      0 (width (edge P r D.width) (bound P w r D.width)) (!(Tap.bit w a)) := by
  rw [canonical,focus]
  have h := (connection (D:=D) (w:=w) a l o g).2.1
  exact ⟨h.near,h.blank⟩

theorem result (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true) :
    reports (source P r D a n w) ↔ Tap.bit w a=true :=
  detector (aligned P r D.width) (exterior (D:=D) (w:=w) a l o g).1 (launch l o g) n

theorem earlyHit (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true)
    (f : Tap.bit w a=true) :
    hit (source P r D a n w) (cutoff (date P r D.width) n-3) := by
  have h := launch (D:=D) (w:=w) l o g
  rw [f] at h
  exact pass (alarm (aligned P r D.width) h n) (by unfold cutoff;omega)

theorem terminal (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true)
    (f : Tap.bit w a=false) {t : Nat} (d : cutoff (date P r D.width) n≤t) :
    run (source P r D a n w) t 0=true := by
  have h := launch (D:=D) (w:=w) l o g
  rw [f] at h
  have e := aligned P r D.width
  have z := (exterior (D:=D) (w:=w) a l o g).1
  exact Quiet.fixed ⟨fun t l i u=>rhythm e z h n i u l,lit e h n⟩ d

theorem same {i : Int} (l : edge P r D.width≤i) :
    layout P r D a n w i=board P r D a w i := by
  have p : 0<date P r D.width := (aligned P r D.width).2
  rw [layout,view,source,instrument,close,if_neg (by unfold origin point;omega),
    seat,view,canonical,view,origin]
  congr 1
  omega

theorem installed (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word) :
    Tap.Bank (layout P r D a n w) P r D a w := by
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
    rw [same (by unfold edge line;omega)]
    exact g.1 _ l
  intro k l
  have z : k<Reel.span P r D.width := by
    rw [Reel.size,D.size] at l
    exact l
  rw [same (by unfold edge line;omega)]
  exact g.2 _ l

theorem raw (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true) :
    frame (layout P r D a n w) (Reel.tick r q) (Reel.site (-8) r q+6)=Tap.bit w a := by
  rw [←(connection (D:=D) (w:=w) a l o g).1]
  apply Ruler.same (a:=edge P r D.width) (fun i u=>same u)
  have z := Reel.inside _ g
  unfold Reel.site Reel.start axis Reel.line edge line Reel.span
  omega

theorem support (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word)
    (v : Bool) (i : Int) (h : origin P r D.width n+i≠-2) (e : origin P r D.width n+i≠-1) :
    source P r D a n (w.set a v) i=source P r D a n w i := by
  rw [source,source,instrument,instrument,close,close]
  split
  · rfl
  rw [seat,seat,view,view,canonical,canonical,view,view,←Int.add_assoc,←origin]
  exact Axle.support P r D a w v _ h e

theorem ends (P : Word) (r : Nat) (D : Reel.Plan) (a n : Nat) (w : Word) :
    HiddenTile.Restart.Past (source P r D a n w) (-4*↑(cutoff (date P r D.width) n)) ∧
      Pulse.Blank (source P r D a n w) (↑(bound P w r D.width)-origin P r D.width n) := by
  refine ⟨past _ _,?_⟩
  intro i e
  have p : 0<date P r D.width := (aligned P r D.width).2
  unfold origin edge line point at e
  rw [source,instrument,close,if_neg (by omega),seat,view,canonical,view]
  apply east
  unfold edge line point
  omega

end Rule30.TrackSpool.Spindle.Axle.Station
