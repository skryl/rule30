import Rule30.TrackSpoolSpindleAxleDialMeterUse
import Rule30.TrackSpoolSpindleAxleDialFixed

/-!
A fixed-payload eight-phase computation followed by conditional signed
arithmetic and a local residue test. Both outer backgrounds are blank.
The operand intervention changes the result on the same board.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
set_option Elab.async false

def Execute (x : Row) (T : Nat) (s : ListOf) (b : Bool) :=
  let t := arrive T s b
  12∣t ∧ (t:Int)=↑(base T s.length)+12*count s b ∧
    Branch (frame x t) (address T s.length) (mod4 (count s b)) (value s b) ∧
    ∀p e w,s=p++e::w → Use x T p e w b

theorem execute {x : Row} {T L : Nat} {b : Bool}
    (h : Bank.Boot x T L b) (y : Row) (s : ListOf) :
    Execute (prepared x y T s) T s b := by
  obtain ⟨l,t,u⟩ := read h y s
  refine ⟨l,t,u,?_⟩
  intro p e w a
  subst s
  exact use h y p e w

theorem same (x y : Row) (T : Nat) (s : ListOf) : Agree (prepared x y T s) x 0 := by
  intro i l
  have h := (ordered T 0).2.2.2
  have g : port T<0 := (Bank.distances T 0).2.2
  rw [prepared,board,install,if_neg (by unfold stop;omega),if_neg (by unfold stop;omega),
    mount,if_neg (by omega)]

theorem preserve {P w : Word} {r a : Nat} {D : Reel.Plan} {x : Row}
    (g : Agree x (canonical P r D a w) 0) :
    Tap.Bank (view x (-edge P r D.width)) P r D a w := by
  have eq (i : Int) (l : edge P r D.width≤i) :
      view x (-edge P r D.width) i=Axle.board P r D a w i := by
    rw [view,g _ (by omega),canonical,view]
    congr 1
    omega
  intro i b e
  have h := Axle.installed P r D a w i b e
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
    rw [eq _ (by unfold edge Axle.line;omega)]
    exact h.1 _ l
  intro t l
  have z : t<Reel.span P r D.width := by
    rw [Reel.size,D.size] at l
    exact l
  rw [eq _ (by unfold edge Axle.line;omega)]
  exact h.2 _ l

def origin (P w : Word) (f : Reel.Mask) (j : Nat) :=
  canonical P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (Tap.position w j) w
def build (P w : Word) (f : Reel.Mask) (j : Nat) (s : ListOf) :=
  prepared (origin P w f j) (fun _=>false) (date P (Pass.depth w) (P.length+1)) s

def Physical (P w : Word) (f : Reel.Mask) (j : Nat) (s : ListOf) :=
  let r := Pass.depth w
  let m := P.length+1
  let T := date P r m
  let z := Bank.probe P r m 0
  let x := build P w f j s
  Pulse.Blank x (Bank.eastSize P w r m) ∧
    (∀i,i<address T s.length-48 → x i=false) ∧
    frame x (Reel.tick r 0) (z+6)=Tap.signal w j ∧
    Execute x T s (Tap.signal w j)

def Full (P w : Word) (f : Reel.Mask) (j : Nat) (s : ListOf) :=
  let r := Pass.depth w
  let y := view (build P w f j s) (-edge P r (P.length+1))
  (∀i,i≤Reel.limit w → Tap.observe P y r (Tap.position w j) w.length i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
    Physical P w f j s

variable {P w : Word} {k : Nat}

theorem physical (g : P[0]?=some true) (w : Word) (f : Reel.Mask)
    (j : Nat) (s : ListOf) : Physical P w f j s := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  let a := Tap.position w j
  let T := date P r D.width
  obtain ⟨l,o⟩ := Tap.accepted w j
  have h := Bank.selected (D:=D) (w:=w) l o g
  have e := (exterior (D:=D) (w:=w) a l o g).2
  have q : Agree (build P w f j s) (origin P w f j) 0 := same _ _ _ _
  refine ⟨?_,?_,?_,execute h.boot _ _⟩
  · intro i p
    exact (q i (by omega)).trans (e i p)
  · intro i p
    rw [build,prepared,board,install,if_pos]
    rw [(terminal s _ false).1]
    exact p
  have a : 0≤Bank.probe P (Pass.depth w) D.width 0+6 := by have := h.place;omega
  exact (q.front _ _ a).trans h.raw

theorem complete (g : P[0]?=some true) (h : w.length%2^(k+2)=2^k)
    (f : Reel.Mask) (j : Nat) (s : ListOf) : Full P w f j s := by
  refine ⟨?_,physical g w f j s⟩
  intro i l
  have a : Agree (build P w f j s) (origin P w f j) 0 := same _ _ _ _
  exact ((preserve (D:=Reel.echo P (Pass.depth w) f) a).same l).trans (Reel.through P f h l)

theorem source {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {u : List α}
    (g : Track.Ready c u) (e : Forecast.Front a c u w)
    (f : Reel.Mask) (x : α) (s : ListOf) :
    let j := Forecast.address a x
    Full (a.program c) w f j s ∧ (Tap.signal w j=true ↔ (Track.step c u)[0]?=some x) := by
  have h := (Forecast.projection a c ne g e).1
  exact ⟨complete (Herald.starts a c) h f _ s,
    (Tap.on _ _).trans (Forecast.nextLetter a c ne g e x)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
