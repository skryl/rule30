import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanRestart

/-! The opposite reply uses thirteen cells. Its easternmost
cell is the other active rail of the same Fan gate. The word is
absent across every pair of quiet cells, including mixed data. -/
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
namespace Negative

def symbol : Nat := 3685
def present (x : Row) (n : Nat) := ∀i<13,x (-↑(n+i:Nat))=symbol.testBit i

def ones (u : Nat) := u &&& (u >>> 2) &&& (u >>> 5) &&& (u >>> 6) &&& (u >>> 9) &&& (u >>> 10) &&& (u >>> 11)
def zeros (u : Nat) := (u >>> 1) ||| (u >>> 3) ||| (u >>> 4) ||| (u >>> 7) |||
  (u >>> 8) ||| (u >>> 12)
def clear (u : Nat) := (ones u &&& zeros u)%2^3741=ones u%2^3741

def join (u v : Nat) := (u%2^3741) ||| (v <<< 3741)

theorem miss {u j : Nat} (c : clear u) (l : j<3741) :
    ¬∀i<13,u.testBit (i+j)=symbol.testBit i := by
  intro h
  have v := congrArg (fun z : Nat => z.testBit j) c
  dsimp only [ones,zeros] at v
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    decide_eq_true l,Bool.true_and] at v
  rw [h 2 (by decide),h 5 (by decide),h 6 (by decide),h 9 (by decide),h 10 (by decide),
    h 11 (by decide),h 1 (by decide),h 3 (by decide),h 4 (by decide),h 7 (by decide),
    h 8 (by decide),h 12 (by decide),show u.testBit j=symbol.testBit 0 by simpa using h 0 (by decide)] at v
  exact (by decide : ¬(symbol.testBit 0 && symbol.testBit 2 && symbol.testBit 5 &&
    symbol.testBit 6 && symbol.testBit 9 && symbol.testBit 10 && symbol.testBit 11 &&
    (symbol.testBit 1 || symbol.testBit 3 || symbol.testBit 4 || symbol.testBit 7 ||
      symbol.testBit 8 || symbol.testBit 12))=
    (symbol.testBit 0 && symbol.testBit 2 && symbol.testBit 5 && symbol.testBit 6 &&
      symbol.testBit 9 && symbol.testBit 10 && symbol.testBit 11)) v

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

theorem hit {x : Row} {n k : Nat} (g : Ready x n k false) :
    present (frame x (1019+29*k)) (n+1491) := by
  have c : ∀i : Fin 13,(Pilot.state false).testBit (2+i.val)=symbol.testBit i.val := by
    decide +kernel
  intro i h
  rw [show n+1491+i=n+1489+(2+i) by omega]
  exact (g.state _ (by omega)).trans (c ⟨i,h⟩)

theorem bare (b c : Bool) : ∀r : Fin 29,clear (join
    (phaseAt (dawn b) 23 r.val) (phaseAt (dawn c) 23 r.val)) := by
  cases b <;> cases c <;> unfold clear <;> decide +kernel

variable {x : Row} {n : Nat} {v : Cells}

theorem absent (s : Fresh x n v) (q : Quiet x n 23) (j t : Nat) (e : n≤j) :
    ¬present (frame x t) j := by
  let i := (j-n)/3741
  have h := s.all q i t
  have d := s.all q (i+1) t
  rw [Nat.mul_succ,←Nat.add_assoc] at d
  rw [show j=n+3741*i+(j-n)%3741 by unfold i;omega]
  exact two h d (bare _ _ ⟨t%29,by omega⟩) (by omega)

def reply (x : Row) := ∀i : Nat,i<13 → x (-468-↑i)=symbol.testBit i

theorem located (x : Row) (t : Nat) :
    reply (run x t) ↔ present (frame x t) (t+468) := by
  unfold reply present
  simp only [Ruler.frame,show ∀i : Nat, -↑(t+468+i:Nat)+(↑t:Int)= -468-↑i by intro;omega]

theorem raw {x : Row} (g : reply x) : x (-469)=false := by
  have z := g 1 (by decide)
  rw [show (-468:Int)-↑(1:Nat)= -469 by omega] at z
  exact z

end Negative

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
