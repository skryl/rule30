import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeExterior
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteBoard

/-! Physical words for the entire instruction list. All statements are on one initial row. -/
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

def layer : Token → RingScan.Tape → RingScan.Tape
  | .literal b,s => Rec.concat (Tile.dawn b).testBit 3741 s
  | .panel r a b,s =>
    Rec.concat (sensor a).testBit 2075 (Rec.concat (code b).testBit 763
      (places r 16 (sockets (compensate r) (17+4*r) s)))

def wire : List Token → RingScan.Tape → RingScan.Tape
  | [],s => s
  | c::u,s => layer c (wire u s)

theorem connected (u v : List Token) (s : RingScan.Tape) :
    wire (u++v) s=wire u (wire v s) := by
  induction u with
  | nil => rfl
  | cons t u ih => rw [List.cons_append,wire,wire,ih]

structure Panel (x : Row) (n r : Nat) (a b : Bool) : Prop where
  front : Strip x n 2075 (sensor a)
  command : Strip x (n+2075) 763 (code b)
  bank : Pair.Stack x (n+2838) 16 (path r)
  pads : Packed x (n+3037+481*r) (17+4*r) (space r)

def Holds (x : Row) (n : Nat) : Token → Prop
  | .panel r a b => Panel x n r a b
  | .literal b => Strip x n 3741 (Tile.dawn b)

variable {x : Row} {n k r : Nat} {a b : Bool} {c : Token}
  {s : RingScan.Tape} {u : List Token}

theorem separate (h : West x n=layer c s) :
    Holds x n c ∧ West x (n+length c)=s := by
  cases c with
  | literal b => exact cut (w:=Tile.dawn b) (m:=3741) h
  | panel r a b =>
    rw [layer] at h
    obtain ⟨f,i⟩ := cut h
    obtain ⟨g,j⟩ := cut i
    obtain ⟨v,y⟩ := fromUses j
    obtain ⟨p,q⟩ := fromPads y
    rw [show n+2075+763+199+481*r+715*compensate r=n+width r by unfold width;omega] at q
    exact ⟨⟨f,g,v,p⟩,q⟩

theorem suffix (h : West x n=wire u s) : West x (n+rays u)=s := by
  induction u generalizing n with
  | nil => simpa only [rays,Nat.add_zero] using h
  | cons c u ih =>
    rw [rays,←Nat.add_assoc]
    exact ih (separate (c:=c) h).2

theorem awaken (g : Strip x n 3741 (Tile.dawn b))
    (f : Arrival x n 23 (6+29*k)) : Tile.Cell (frame x 6) n b :=
  (Tile.initial _).ready g (fun i l => f.prior i (by omega)) (Tile.wake _)

theorem dataPass (g : Strip x n 3741 (Tile.dawn b)) (l : 2≤n)
    (f : Arrival x n 23 (6+29*k)) :
    Arrival x (n+3741) 23 (6+29*(k+Tile.cost b)) := by
  have d := (awaken g f).through l (Rearm.ready f)
  have q := (Tile.initial _).carries g (t:=6) (fun i h => f.prior i (by omega))
  refine ⟨by omega,?_,by rw [Ruler.add];exact d.active⟩
  intro i e
  by_cases h : i<6
  · exact q _ h
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤i)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (d.prior y (by omega)).trans (clock_congr (by omega))

theorem Panel.pulse (g : Panel x n r a b) (l : 2≤n)
    (f : Arrival x n 23 (6+29*k)) :
    Pair.Signal x (n+2838) 16 (2043+29*k) (some (gate a b)) :=
  (route l f g.front g.command).2

theorem Holds.pass (g : Holds x n c) (l : 2≤n) (f : Arrival x n 23 (6+29*k)) :
    Arrival x (n+length c) 23 (6+29*(k+price c)) := by
  cases c with
  | literal b => exact dataPass g l f
  | panel r a b =>
    change Panel x n r a b at g
    have h := passAt g.bank g.pads (g.pulse l f)
    rw [←quietCost,show 29*fee r+(6+29*(k+r*(gate a b).toNat))=
      6+29*(k+(fee r+r*(gate a b).toNat)) by omega] at h
    exact h

theorem cross (h : West x n=wire u s) (l : 2≤n) (f : Arrival x n 23 (6+29*k)) :
    Arrival x (n+rays u) 23 (6+29*(k+periods u)) := by
  induction u generalizing n k with
  | nil => simpa only [rays,periods,Nat.add_zero]
  | cons c u ih =>
    obtain ⟨e,v⟩ := separate (c:=c) h
    rw [rays,periods,←Nat.add_assoc,←Nat.add_assoc k]
    exact ih v (by omega) (e.pass l f)

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
end Rule30.LampStop.Carrier29.Rim
