import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeTape
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteSilent

/-! Neither receiver word occurs on a dormant program, including across instruction boundaries. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching

open Rearm (West)
open Token

/-- The first and last twelve cells are compared in their actual clock phases. -/
theorem frontCheck (a : Bool) : ∀i : Fin 29,
    checked (phaseAt (sensor a) 23 i.val) 2075 (23+i.val) (9+i.val) := by
  cases a <;> unfold checked Tile.Mark.clear Tile.Negative.clear <;> decide +kernel

theorem commandCheck (b : Bool) : ∀i : Fin 29,
    checked (phaseAt (code b) 9 i.val) 763 (9+i.val) (16+i.val) := by
  cases b <;> unfold checked Tile.Mark.clear Tile.Negative.clear <;> decide +kernel

theorem leafCheck (b : Bool) : ∀i : Fin 29,
    checked (phaseAt (Tile.dawn b) 23 i.val) 3741 (23+i.val) (23+i.val) := by
  cases b <;> unfold checked Tile.Mark.clear Tile.Negative.clear <;> decide +kernel

variable {x : Row} {n t k r : Nat} {a b : Bool} {c : Token}
  {s : RingScan.Tape} {u : List Token}

theorem during {w m p q : Nat} (g : Pass w m p q) (l : 12≤m ∧ m≤3741)
    (h : Strip x n m w) (f : Quiet x n p)
    (e : ∀i : Fin 29,checked (phaseAt w p i.val) m (p+i.val) (q+i.val))
    (z : Blank (frame x t) (n+m) (q+t)) : Blank (frame x t) n (p+t) := by
  have y := g.still h (t:=t) (fun i _ => f i)
  have v := small l (e ⟨t%29,by omega⟩)
  exact z.add (v.period (by dsimp;omega) (by dsimp;omega)) y

theorem Panel.silent (h : Panel x n r a b) (q : Quiet x n 23) :
    Quiet x (n+width r) 23 := by
  have y := Route.rest h.bank (Route.quiet h.front h.command q)
  have u := y.through (u:=space r) (v:=[]) (by rw [List.append_nil];exact h.pads)
  rw [space,List.length_replicate,show n+2838+199+481*r+715*compensate r=n+width r by
    unfold width;omega] at u
  have f := (restore r).1
  exact fun i => (u i).trans (clock_congr (by omega))

theorem Holds.silent (h : Holds x n c) (q : Quiet x n 23) : Quiet x (n+length c) 23 := by
  cases c with
  | literal b => exact (Tile.initial b).silent h q
  | panel r a b => exact Panel.silent h q

theorem Panel.none (h : Panel x n r a b) (q : Quiet x n 23)
    (c : Blank (frame x t) (n+width r) (23+t)) : Blank (frame x t) n (23+t) := by
  have d := (sense a).silent h.front q
  have p := (write b).silent h.command d
  have y := Route.rest h.bank p
  have f := (restore r).1
  have z : Blank (frame x t) (n+3037+481*r+715*compensate r) (17+4*r+t+5*compensate r) := by
    rw [show n+3037+481*r+715*compensate r=n+width r by unfold width;omega]
    exact c.period (by omega)
  have j := z.pads (Carrier29.quiet (t:=t) h.pads (fun i _ => y i))
  rw [show 17+4*r+t=16+t+1+4*r by omega] at j
  have k := Blank.line (Pair.quiet h.bank (t:=t) (fun i _ => p i)) j
  exact during (sense a) (by decide) h.front q (frontCheck a)
    (during (write b) (by decide) h.command d (commandCheck b) k)

theorem Holds.none (h : Holds x n c) (q : Quiet x n 23)
    (v : Blank (frame x t) (n+length c) (23+t)) : Blank (frame x t) n (23+t) := by
  cases c with
  | literal b => exact during (Tile.initial b) (by decide) h q (leafCheck b) v
  | panel r a b => exact Panel.none h q v

def sky := Tile.Board.west Tile.Board.ordinary

theorem missing (h : West x n=wire u sky) (q : Quiet x n 23) (t : Nat) :
    Blank (frame x t) n (23+t) := by
  induction u generalizing n with
  | nil =>
    have v : Tile.Fresh x n Tile.Board.ordinary := by
      intro j i l
      change x (-↑(n+3741*j+i:Nat))=_
      rw [Nat.add_assoc]
      change West x n (3741*j+i)=_
      rw [h,wire,sky,Tile.Board.west,show (3741*j+i)%3741=i by omega]
      rfl
    exact guardStock v q t
  | cons c u ih =>
    obtain ⟨g,y⟩ := separate (c:=c) h
    exact g.none q (ih y (g.silent q))

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
end Rule30.LampStop.Carrier29.Rim
