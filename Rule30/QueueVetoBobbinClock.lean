import Rule30.QueueVetoBobbinAperture

/-! Physical clock and stationary sender. Header loading uses
the unchanged five Bobbin rules in order. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192
open Frontier.Dual (Loaded)

def station (n k : Nat) := cutAt n-3-31+↑(trigger n k)
def boundary (n k : Nat) := station n k-41*↑(trigger n k)

theorem distance (n : Nat) : cutAt n= -2*↑(flight n) := rfl

variable (w : Word) (k : Nat)

theorem received : Loaded (frame (line w k) (land w.length k)) (cutAt w.length) := by
  constructor
  intro i l
  rw [land,←impact,through w k _ _ (by rw [distance] at l;omega),Window.impact,labelLength]
  have h := Window.received (labels w) (offset w.length k)
  rw [labelLength] at h
  exact h.lower _ l

theorem response :
    Coupler.Panel (run (line w k) (trigger w.length k)) (station w.length k) ∧
    run (line w k) (trigger w.length k) (station w.length k+31)=parity w := by
  let n := w.length
  have p := (received w k).panel
  have e := (received w k).output
  rw [←Ruler.add,←trigger] at p e
  change frame _ _ _=(impact w k (flight n) (cutAt n) || impact w k (flight n) (cutAt n+1)) at e
  rw [levels w k _ (gap n).1 (Nat.le_refl _) _ (by rw [distance];omega) (by rw [distance];omega),
      levels w k _ (gap n).1 (Nat.le_refl _) _ (by rw [distance];omega) (by rw [distance];omega),
      Bool.or_self] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [station,show cutAt w.length-3-31+↑(trigger w.length k)-↑i=
      cutAt w.length-3-31-↑i+↑(trigger w.length k) by omega]
    exact p.1 _
  · intro i l
    rw [station,show cutAt w.length-3-31+↑(trigger w.length k)+1+↑i=
      cutAt w.length-3-31+1+↑i+↑(trigger w.length k) by omega]
    exact p.2 _ l
  rw [station,show cutAt w.length-3-31+↑(trigger w.length k)+31=
    cutAt w.length-3+↑(trigger w.length k) by omega]
  exact e

theorem header (i : Int) (h : crown w.length≤i) : line w k i=top w.length i :=
  Copper.upper _ _ _ _ _ h

theorem east (n : Nat) : top n=Copper.place socket.base (-(crown n)) := by
  funext i
  rw [top,Copper.place,show i-crown n= -crown n+i by omega]

def baseClock : Clock where
  x := line w k
  d := crown w.length
  P := rate
  E := 0
  B j := Copper.locate (line w k) (crown w.length) (boundary w.length k) (rate*2^j)
  H i h := by
    rw [Ruler.same (header w k) _ _ h,header w k _ h,east,frame,Copper.translate,
      ←Int.add_assoc,Copper.place]
    rw [rpm]
    exact socket.clock.fixed 2 _ (show 0≤ -crown w.length+i by omega)
  L j := Copper.found (Copper.rewound (response w k).1.1)
    (by have := gap w.length;unfold boundary station crown;omega) (by
      rw [rpm,Nat.mul_assoc,Nat.mul_comm 2 (2^j),←Nat.pow_succ]
      exact socket.dyad _)

def epoch := age 0 (input w)
def clock : Clock where
  x := (baseClock w k).row (epoch w)
  d := (baseClock w k).d
  P := (baseClock w k).P
  E := epoch w
  B := (baseClock w k).distance
  H i h := by
    rw [Ruler.same ((baseClock w k).fixed (epoch w)) _ _ h,
      (baseClock w k).fixed _ _ h]
    exact (baseClock w k).H i h
  L j := by
    have g := ((baseClock w k).front (epoch w) j).1
    rw [Clock.add] at g
    exact g

theorem row_eq (t : Nat) :
    (clock w k).row t=(baseClock w k).row (epoch w+t) := by
  rw [Clock.add];rfl

theorem tap_eq (j : Nat) : (clock w k).tap j=(baseClock w k).tap j := by
  apply ((clock w k).change j).unique
  rw [row_eq]
  exact (baseClock w k).front _ _

theorem table : Queue.Binary.Loaded (clock w k) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  have p : (clock w k).x (crown w.length+↑i)=top w.length (crown w.length+↑i) :=
    ((baseClock w k).fixed _ _ (show crown w.length≤crown w.length+↑i by omega)).trans
      (header w k _ (by omega))
  rw [List.getElem_ofFn,show (clock w k).d=crown w.length from rfl,p,
    top,show crown w.length+↑i-crown w.length=↑i by omega,
    Copper.GuardFork.Socket.base,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  change ((Queue.Fast.raw program)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem strict (j : Nat) : (baseClock w k).tap j+↑j<crown w.length := by
  induction j with
  | zero =>
    have a := ((baseClock w k).change 0).1
    have p : (baseClock w k).tap 0<crown w.length := by
      apply Int.lt_of_not_ge
      intro g
      exact a ((baseClock w k).fixed _ _ g)
    omega
  | succ j ih =>
    have := (baseClock w k).decrease j
    omega

end Rule30.QueueVeto.Bobbin
