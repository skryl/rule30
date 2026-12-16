import Rule30.CopperGuardDuetPulse

/-!
Attach the ordinary binary queue clock, including the raw table
for the chosen program. Its anchor is the eastern edge of the
entire Duet computation. The rank is measured from that anchor.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

theorem header (i : Int) (h : b.crown≤i) : b.line i=b.top i :=
  Copper.upper _ _ _ _ _ h

theorem east : b.top=Copper.place b.socket.base (-(b.crown)) := by
  funext i
  rw [top,Copper.place,show i-b.crown= -b.crown+i by omega]

def baseClock : Clock where
  x := b.line
  d := b.crown
  P := b.rate
  E := 0
  B j := Copper.locate (b.line) (b.crown) (b.boundary) (b.rate*2^j)
  H i h := by
    rw [Ruler.same (b.header) _ _ h,b.header _ h,east,frame,Copper.translate,
      ←Int.add_assoc,Copper.place]
    exact b.socket.returns _ (show 0≤ -b.crown+i by omega)
  L j := Copper.found (Copper.rewound (b.response).1.1)
    (by have := b.gap;unfold boundary station crown;omega) (by
      exact b.socket.dyad _)

variable (w : Word)

def epoch := age 0 w
def clock : Clock where
  x := (b.baseClock).row (epoch w)
  d := (b.baseClock).d
  P := (b.baseClock).P
  E := epoch w
  B := (b.baseClock).distance
  H i h := by
    rw [Ruler.same ((b.baseClock).fixed (epoch w)) _ _ h,
      (b.baseClock).fixed _ _ h]
    exact (b.baseClock).H i h
  L j := by
    have g := ((b.baseClock).front (epoch w) j).1
    rw [Clock.add] at g
    exact g

theorem row_eq (t : Nat) :
    (b.clock w).row t=(b.baseClock).row (epoch w+t) := by
  rw [Clock.add];rfl

theorem tap_eq (j : Nat) : (b.clock w).tap j=(b.baseClock).tap j := by
  apply ((b.clock w).change j).unique
  rw [row_eq]
  exact (b.baseClock).front _ _

theorem table : Queue.Binary.Loaded (b.clock w) b.program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  have p : (b.clock w).x (b.crown+↑i)=b.top (b.crown+↑i) :=
    ((b.baseClock).fixed _ _ (show b.crown≤b.crown+↑i by omega)).trans
      (b.header _ (by omega))
  rw [List.getElem_ofFn]
  change (b.clock w).x (b.crown+↑i)=_
  rw [p,
    top,show b.crown+↑i-b.crown=↑i by omega,
    Copper.GuardFork.Socket.base,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  change ((Queue.Fast.raw b.program)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem strict (j : Nat) : (b.baseClock).tap j+↑j<b.crown := by
  induction j with
  | zero =>
    have a := ((b.baseClock).change 0).1
    have p : (b.baseClock).tap 0<b.crown := by
      apply Int.lt_of_not_ge
      intro g
      exact a ((b.baseClock).fixed _ _ g)
    omega
  | succ j ih =>
    have := (b.baseClock).decrease j
    omega

end Rule30.Copper.GuardDuet.Board
