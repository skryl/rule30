import Rule30.QueueDialChoirBank

/-! A 143-fold strobe and any fixed start delay preserve every rightmost moving tap. The header may sit anywhere on the upper rail. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


variable (c : Clock)

private theorem turns (j k : Nat) (i : Int) (l : c.tap j≤i) :
    c.row (2^(j+1)*k) i=c.x i := by
  induction k with
  | zero => rw [Nat.mul_zero,c.zero]
  | succ k ih =>
    rw [Nat.mul_succ]
    have g := c.decrease j
    exact ((c.front _ (j+1)).2 i (by omega)).trans ih

theorem odd (j : Nat) : Rightmost (frame c.x (143*c.P*2^j)) c.x (c.tap j) := by
  have e : 143*c.P*2^j=c.P*(2^(j+1)*71+2^j) := by
    rw [Nat.mul_comm 143,Nat.mul_assoc,Nat.pow_succ]
    congr 1;omega
  rw [e]
  have g := c.front (2^(j+1)*71) j
  exact ⟨fun h => g.1 (h.trans (turns c j 71 _ (Int.le_refl _)).symm),
    fun i l => (g.2 _ l).trans (turns c j 71 i (Int.le_of_lt l))⟩

theorem front (s j : Nat) :
    Rightmost (frame (frame c.x s) (143*c.P*2^j)) (frame c.x s) (c.tap j) := by
  rw [←Ruler.add,Nat.add_comm,Ruler.add]
  exact Ruler.front (odd c j) s

def pulse (s e : Nat) (d : Int) (g : c.d≤d) : Clock where
  x := frame c.x s
  d := d
  P := 143*c.P
  E := e
  B j := (d-c.tap j).toNat
  H i h := by
    rw [←Ruler.add,Nat.add_comm,Ruler.add,Nat.mul_comm 143]
    exact Ruler.same (c.fixed 143) s i (by omega)
  L j := by
    rw [show d-↑(d-c.tap j).toNat=c.tap j by unfold Clock.tap;omega]
    exact (front c s j).1

theorem shared (s e : Nat) (d : Int) (g : c.d≤d) (j : Nat) :
    (pulse c s e d g).tap j=c.tap j :=
  ((pulse c s e d g).change j).unique (front c s j)

theorem display (t e : Nat) (d : Int) (g : c.d≤d) (i : Int) (l : c.d≤i) :
    (pulse c (t+143*c.P*e) e d g).x i=frame c.x t i := by
  change frame c.x (t+143*c.P*e) i=_
  rw [Nat.add_comm,Ruler.add,Nat.mul_comm 143,Nat.mul_assoc]
  exact Ruler.same (c.fixed (143*e)) _ i l

theorem path (t e : Nat) (d : Int) (g : c.d≤d) (n : Nat) :
    (pulse c (t+143*c.P*e) e d g).row n=frame c.x (t+143*c.P*(e+n)) := by
  change frame (frame c.x (t+143*c.P*e)) (143*c.P*n)=_
  rw [←Ruler.add,Nat.mul_add,Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
