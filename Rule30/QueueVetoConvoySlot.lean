import Rule30.QueueVetoConvoySource

/-! A slot takes a command number and a physical tick. It has no
inputs for the marker, next symbol or desired decision. Its two
taps are set low at the nominal ages for a zero in each field.
The actual pulse then travels past the intervening trailer tap. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)

structure Slot where
  c : Clock
  dyad : ∀k, c.P*2^k%13≠0
  i : Nat
  t : Nat

namespace Slot
variable (w : Slot)

def r := w.c.tap (w.i+1)
def T := w.c.P*2^(w.i+1)
def rate := 13*w.c.P
def nominal (v : Word) := w.rate*(age w.i v-w.c.E)

def root := Copper.stitch w.c.x (fun _ => false) (w.r+1) (w.nominal [false])
def blank := Copper.stitch w.root (fun _ => false) w.r w.t
def lane := frame w.blank w.t
def a := w.lane w.r

def g1 := Copper.Dart.floorGap w.lane w.r w.T
def middle := toe w.r w.g1
def g2 := Copper.Dart.floorGap w.lane w.middle (w.T+w.T)
def g := w.g1+w.g2
def l := toe w.r w.g
def j := mouth w.r w.g
def endAt := duration w.g
def atWire := w.t+w.endAt

def anchor := Copper.stitch w.blank (fun _ => false) (w.l+1)
    (w.nominal [w.a,false,false])
def b := frame w.anchor w.t w.l
def tongue : Row := fun i => (Delivery.base (kind w.g)).testBit (i-w.j).toNat
def stem := Copper.stitch w.anchor w.tongue w.l (w.t+flight w.g)
def seed := Copper.plug w.stem w.j w.atWire
def station := w.j-31+↑w.atWire
def floor := w.station-41*↑w.atWire

theorem inside : w.r<w.c.d := by
  apply Int.lt_of_not_ge
  intro v
  exact (w.c.change (w.i+1)).1 (w.c.fixed _ _ v)

theorem top (i : Int) (e : w.r<i) : w.blank i=w.c.x i := by
  rw [blank,Copper.upper _ _ _ _ _ (by omega),root,Copper.upper _ _ _ _ _ (by omega)]

theorem east : Rightmost (frame w.lane w.T) w.lane w.r := by
  have h : Rightmost (frame w.blank w.T) w.blank w.r :=
    Copper.GuardMeet.transfer (w.c.change (w.i+1)) w.top
  rw [lane,←Ruler.add,Nat.add_comm,Ruler.add]
  exact Ruler.front h _

theorem clear (i : Int) (e : i<w.r) : w.lane i=false :=
  Copper.lower _ _ _ _ _ e

theorem mid : 0<w.g1 ∧ w.g1≤4*w.T ∧
    Rightmost (frame w.lane (w.T+w.T)) w.lane w.middle :=
  Copper.Dart.gap w.east w.clear

theorem west : 0<w.g2 ∧ w.g2≤4*(w.T+w.T) ∧
    Rightmost (frame w.lane ((w.T+w.T)+(w.T+w.T))) w.lane w.l := by
  rw [show w.l=w.middle-↑w.g2 by unfold l g middle toe;omega]
  exact Copper.Dart.gap w.mid.2.2 (fun i e => w.clear _ (by unfold middle toe at e;omega))

theorem distances : w.j<w.l ∧ w.l<w.middle ∧ w.middle<w.r ∧
    w.l≤w.j+7 ∧ w.endAt≤6*w.T+5 := by
  have p := w.mid
  have h := w.west
  have z := Delivery.limits (kind w.g)
  change span (kind w.g)>0 ∧ _ at z
  unfold j l middle mouth toe endAt duration flight g at *
  omega

theorem upper (i : Int) (e : w.l<i) : w.seed i=w.blank i := by
  have d := w.distances
  rw [seed,Copper.plug,Copper.upper _ _ _ _ _ (by omega),
    stem,Copper.upper _ _ _ _ _ (by omega),anchor,Copper.upper _ _ _ _ _ (by omega)]

theorem above (i : Int) (e : w.r<i) : w.seed i=w.c.x i := by
  have d := w.distances
  rw [w.upper _ (by omega),w.top _ e]

theorem kept (i : Int) (e : w.l<i) : frame w.seed w.t i=w.lane i :=
  Ruler.same (a:=i) (fun k l => w.upper _ (by omega)) _ _ (Int.le_refl i)

theorem firstLow : frame w.seed (w.nominal [false]) w.r=false := by
  have d := w.distances
  have e (i : Int) (h : w.r≤i) : w.seed i=w.root i := by
    rw [w.upper _ (by omega),blank,Copper.upper _ _ _ _ _ h]
  rw [Ruler.same e _ _ (Int.le_refl _)]
  exact Copper.lower _ _ _ _ _ (by omega)

theorem floorAnchor (i : Int) (e : w.l≤i) : w.seed i=w.anchor i := by
  have d := w.distances
  rw [seed,Copper.plug,Copper.upper _ _ _ _ _ (by omega),stem,Copper.upper _ _ _ _ _ e]

theorem thirdLow : frame w.seed (w.nominal [w.a,false,false]) w.l=false := by
  rw [Ruler.same w.floorAnchor _ _ (Int.le_refl _)]
  exact Copper.lower _ _ _ _ _ (by omega)

end Slot
end Rule30.QueueVeto.Convoy
