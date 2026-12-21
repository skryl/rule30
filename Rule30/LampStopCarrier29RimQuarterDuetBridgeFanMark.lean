import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanFlow

/-! A fixed local receiver word on the live AND gate. The
12 consecutive cells include its output. A bitwise certificate
rules this word out everywhere in quiet stock, including windows
that straddle two cells with different data. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

namespace Mark

def symbol : Nat := 1475
def present (x : Row) (n : Nat) := ∀i<12,x (-↑(n+i:Nat))=symbol.testBit i

def ones (u : Nat) := u &&& (u >>> 1) &&& (u >>> 6) &&& (u >>> 7) &&& (u >>> 8) &&& (u >>> 10)
def zeros (u : Nat) := (u >>> 2) ||| (u >>> 3) ||| (u >>> 4) ||| (u >>> 5) |||
  (u >>> 9) ||| (u >>> 11)
def clear (u : Nat) := (ones u &&& zeros u)%2^3741=ones u%2^3741

def join (u v : Nat) := (u%2^3741) ||| (v <<< 3741)

theorem miss {u j : Nat} (c : clear u) (l : j<3741) :
    ¬∀i<12,u.testBit (i+j)=symbol.testBit i := by
  intro h
  have v := congrArg (fun z : Nat => z.testBit j) c
  dsimp only [ones,zeros] at v
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    decide_eq_true l,Bool.true_and] at v
  rw [h 1 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),
    h 10 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
    h 9 (by decide),h 11 (by decide),show u.testBit j=symbol.testBit 0 by simpa using h 0 (by decide)] at v
  exact (by decide : ¬(symbol.testBit 0 && symbol.testBit 1 && symbol.testBit 6 &&
    symbol.testBit 7 && symbol.testBit 8 && symbol.testBit 10 &&
    (symbol.testBit 2 || symbol.testBit 3 || symbol.testBit 4 || symbol.testBit 5 ||
      symbol.testBit 9 || symbol.testBit 11))=
    (symbol.testBit 0 && symbol.testBit 1 && symbol.testBit 6 && symbol.testBit 7 &&
      symbol.testBit 8 && symbol.testBit 10)) v

theorem two {x : Row} {n j u v : Nat} (a : Strip x n 3741 u) (b : Strip x (n+3741) 3741 v)
    (c : clear (join u v)) (l : j<3741) : ¬present x (n+j) := by
  intro h
  apply miss c l
  intro i d
  by_cases r : i+j<3741
  · have g : x (-↑(n+(i+j):Nat))=u.testBit (i+j) := a _ r
    rw [join,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp only [decide_eq_true r,Bool.true_and,decide_eq_false (by omega : ¬3741≤i+j),
        Bool.false_and,Bool.or_false]
    rw [←g,show n+(i+j)=n+j+i by omega]
    exact h _ d
  have g : x (-↑(n+3741+(i+j-3741):Nat))=v.testBit (i+j-3741) := b _ (by omega)
  rw [join,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  simp only [decide_eq_false r,Bool.false_and,decide_eq_true (by omega : 3741≤i+j),
    Bool.true_and,Bool.false_or]
  rw [←g,show n+3741+(i+j-3741)=n+j+i by omega]
  exact h _ d

theorem hit {x : Row} {n k : Nat} (g : Ready x n k true) :
    present (frame x (1019+29*k)) (n+1492) := by
  have c : ∀i : Fin 12,(Pilot.state true).testBit (3+i.val)=symbol.testBit i.val := by
    decide +kernel
  intro i h
  rw [show n+1492+i=n+1489+(3+i) by omega]
  exact (g.state _ (by omega)).trans (c ⟨i,h⟩)

end Mark

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
