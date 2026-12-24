import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepEdge
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepTrace

/-! The deep transmission has a wall prefix of arbitrary length,
then the same 105 incoming pairs for all five-bit inputs, followed
by the computed bit and a high neighbour. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
open Carrier (Agree ray)

theorem approach {x : Row} (h : record x) (n t : Nat) (l : t<40*n) :
    line x (64*↑n+58) t=wallPair (64*↑n+58) t := by
  have a : Agree 0 (Wake.view x (t/5)) terminal := (endless h.1 (t/5)).1
  have g : Agree (-14) (Wake.view x (t/5)) wall := by
    intro j b
    rw [a _ (by omega),terminal,if_neg (by omega)]
  have z := slide x (64*↑n+58) (t/5) (t%5)
  rw [show 5*(t/5)+t%5=t by omega] at z
  rw [z,pair,shift,shift,g.after (t%5) _ (by omega),g.after (t%5) _ (by omega),
    drift,drift,wallPair]
  exact Prod.ext (periodic _ _ (by omega)) (periodic _ _ (by omega))

theorem close {x : Row} (h : record x) (n t : Nat) (l : t<105) :
    line x (64*↑n+58) (40*n+t)=trace t := by
  have g := slide x (64*↑n+58) (8*n) t
  rw [show 5*(8*n)=40*n by omega,
    show (8:Int)*↑(8*n:Nat)+2*↑t-(64*↑n+58)=2*↑t-58 by omega] at g
  rw [g,←referenceLine t l,reference,←sync (recovery h n) (pins false false false false false) t l,
    line,pair,pair,slice,slice]
  rfl

theorem read {x : Row} (h : record x) (n : Nat) :
    line x (64*↑n+58) (40*n+105)=(High.answer x,true) := by
  have g := here h (8*n+21) (by omega) (by omega)
  rw [line,pair,slice,slice,show (2:Int)*↑(40*n+105:Nat)-(64*↑n+58)=2*↑(8*n+21:Nat)+110
    by omega,show 40*n+105=5*(8*n+21) by omega,Int.add_assoc,Int.add_assoc]
  exact g

def lead (p : Port) (d : Nat) := 7*(d+(p.pos+15*p.time+403)/448)+(4*p.time)%7

def tick (p : Port) (d : Nat) := p.time+40*lead p d

def distance (p : Port) (d : Nat) : Int := 2*↑p.time-↑p.pos+(64*↑(lead p d)+58)

def path (p : Port) (d : Nat) : Channel :=
  ⟨tick p d+105,distance p d,
    fun i => if i<tick p d then wallPair (distance p d) i else trace (i-tick p d),
    by unfold tick lead;omega⟩

theorem far (p : Port) (d : Nat) : 14+17*↑p.time+448*↑d≤distance p d := by
  unfold distance lead
  omega

theorem relabel (x : Row) (p : Port) (k : Int) (t : Nat) :
    line x (2*↑p.time-↑p.pos+k) (p.time+t)=line (p.atRow x) k t := by
  rw [line,line,pair,pair,slice,slice,slice,slice,Carrier.add,Port.atRow,translate,
    shift,shift]
  congr 2 <;> omega

theorem preceding {x : Row} {p : Port} (h : record (p.atRow x)) (d i : Nat)
    (l : i<tick p d) : line x (distance p d) i=wallPair (distance p d) i := by
  by_cases b : i<p.time
  · have a := far p d
    have g := Port.west (p:=p) h.1
    rw [line,pair,slice,slice,g.after i _ (by omega),g.after i _ (by omega),
      drift,drift,wallPair]
    congr 2 <;> omega
  have a := p.phase
  unfold tick at l
  rw [distance,show i=p.time+(i-p.time) by omega,relabel,approach h _ _ (by omega),
    wallPair,wallPair]
  exact Prod.ext (periodic _ _ (by omega)) (periodic _ _ (by omega))

theorem received {x : Row} {p : Port} (h : record (p.atRow x)) (d : Nat) :
    (path p d).receives x (High.answer (p.atRow x)) := by
  constructor
  · intro i b
    change i<tick p d+105 at b
    change line x (distance p d) i=if i<tick p d then _ else _
    split
    · exact preceding h d i (by omega)
    have a := close h (lead p d) (i-tick p d) (by omega)
    rw [←relabel] at a
    rw [show p.time+(40*lead p d+(i-tick p d))=i by unfold tick at *;omega] at a
    exact a
  have a := read h (lead p d)
  rw [←relabel,←Nat.add_assoc] at a
  exact a

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
