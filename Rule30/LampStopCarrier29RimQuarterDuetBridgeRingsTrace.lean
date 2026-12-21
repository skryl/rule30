import Rule30.LampStopCarrier29RimLift
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRings

/-! Carrier arithmetic on a strip with an open western end.
The quiet certificate is checked once, then reused for each period.
The active trace can be certified independently in shorter pieces. -/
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
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings

open Rearm (West)

def tip (p m : Nat) := Growth.triple (p.testBit (m-2)) (p.testBit (m-1))

def emit (m : Nat) : Trace → Nat → Trace
  | [], _ => []
  | q::v, p => tip p m :: emit m v (next q p)

variable {x : Row} {n m z p r j k : Nat} {v w : Trace}

theorem Strip.out (a : Strip x n m p) (l : 2≤m) : trit x (n+m) 0=tip p m := by
  change ∀i<m,x (-↑(n+i:Nat))=p.testBit i at a
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,tip,
    show (2:Int)-↑(n+m:Nat)= -↑(n+(m-2):Nat) by omega,
    show (1:Int)-↑(n+m:Nat)= -↑(n+(m-1):Nat) by omega,
    a _ (by omega),a _ (by omega)]

theorem Strip.visible (a : Strip x n m p) (l : 2≤m) (f : Shows x n v) :
    Shows x (n+m) (emit m v p) := by
  induction v generalizing x p with
  | nil => intro j h; simp [emit] at h
  | cons q v ih =>
    have g : Shows (frame x 1) n v := by
      intro i h
      have b := f (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at b
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact b
    rw [emit]
    intro t u
    cases t with
    | zero => exact a.out l
    | succ t =>
      rw [List.getElem_cons_succ,Quad.Pulse.Beat.Toggle.trit,Nat.add_comm _ 1,Ruler.add]
      have s : trit x n 0=q := f 0 (by simp)
      exact ih (a.step s) g t (by simp at u;omega)

theorem Strip.piece (a : Strip x n m p) (l : 2≤n) (f : Shows x n v)
    (g : ∃c,Field.Pair.Prime.parts v w c m p=true) : Shows x (n+m) w := by
  obtain ⟨cs,c⟩ := g
  let r := 12+2*v.length+2*w.length
  have u := Lane.view x r
  have d := (u.history (u:=v) l (by unfold r;omega)).mpr f
  have o := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨d⟩ (by
    intro i h
    rw [u _ (by omega),show (↑r-↑(r+n+i:Nat):Int)= -↑(n+i:Nat) by omega]
    exact a _ h) c
  rw [Nat.add_assoc] at o
  exact (u.history (by omega) (by unfold r;omega)).mp o.future

theorem Strip.take (a : Strip x n m p) (l : z≤m) : Strip x n z p :=
  fun i h => a i (by omega)

theorem Strip.drop (a : Strip x n m p) (l : z≤m) :
    Strip x (n+z) (m-z) (p >>> z) := by
  intro i h
  change x (-↑(n+z+i:Nat))=_
  rw [Nat.add_assoc,Nat.testBit_shiftRight]
  exact a _ (by omega)

theorem Strip.cycle (e : advance beat29 p%2^m=p) (i : Fin m) :
    (advance beat29 p).testBit i.val=p.testBit i.val := by
  conv => rhs; rw [←e,Nat.testBit_mod_two_pow]
  simp [i.isLt]

theorem sample (a : Arrival x n 0 (29*r)) (h : j<r) :
    Shows (frame x (29*j)) n beat29 := by
  intro i l
  simp only [beat29,List.length_map,List.length_range] at l
  simp only [beat29,List.getElem_map,List.getElem_range]
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (a.prior _ (by omega)).trans (clock_congr (by omega))

theorem Strip.prior (a : Strip x n m p) (l : 2≤m)
    (e : advance beat29 p%2^m=p) (y : emit m beat29 p=Rearm.carrier z 29)
    (g : Arrival x n 0 (29*r)) :
    ∀j<29*r,trit x (n+m) j=Carrier29.clock (z+j) := by
  intro j hj
  have h : j/29<r := by omega
  have f := (a.wait (Strip.cycle e) g (Nat.le_of_lt h)).visible l (sample g h)
  rw [y] at f
  have d := f (j%29) (by simp [Rearm.carrier];omega)
  simp only [Rearm.carrier,List.getElem_map,List.getElem_range] at d
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,show 29*(j/29)+j%29=j by omega] at d
  exact d.trans (clock_congr (by omega))

end Adjust.Quarter.Duet.Bridge.Rings
end Rule30.LampStop.Carrier29.Rim
