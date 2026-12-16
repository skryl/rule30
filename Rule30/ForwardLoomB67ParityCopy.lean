import Rule30.ForwardLoomB67ParityPanel

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

/-! A nondestructive read. One tick after the accumulator has been
restored, a single physical site emits b if enabled and zero otherwise.
The original six-bit fringe bounds at tick 31 suffice. -/
open Quad.Glider
open Quad.Glider.Courier
open Packet Plan.Packed

def copy (b : Bool) : Op := ⟨b,false,b⟩

theorem unchanged (b q : Bool) : (copy b).eval q=q := by cases b <;> cases q <;> rfl

private def schedule : Bool → Nat
  | false => 0xaeaeaeaeaeaeaeae262462446620424460bb13bb13bb13bb13200c4808440840480022c224c4628004c0063d3215263d3215210195218501952185151c01888914018800179625121796251210849084901481849051c958c9914848c90e7d7e5d7e7d7e5d71f7d7b5d7f7d7b5d71fdfdfdfdfdfdfdfd34646044646040442023a323a323a323a32c6c084404680844002726272627262726264c22442648024420363336333633363324040484880404840066c42444668424440bf3abf3abf3abf3a20086048600842486050c158c9904048c90e6d7e457e6d7e4571e7d5a555e7d5a5551e595e594e595e59411796259217962592108491849014818490d9c958c9994858c90
  | true => 0xd988588899085880033b633b633b633b6222c024c0628004c00675265526752655210705258507052585151c158c0914048c006757655667576556107872587078725871d1c150c1914050c1057175717571757172c8c84888884848880ae26ae26ae26ae2620044244440042440012922082129220821110910091108100101191019111910191198881888900818880ba1aba1aba1aba1a200060086000400860c8c148818840488102627262726272627240404048804040480c6c48444468484440a7a6a7a6a7a6a7a620486240202842402008091849010818490d9895889990858890bbbfbbbfbbbfbbbf2a2c6a4c6628484c60e7d7e5d7e7d7e5d71f7d7f5d7f7d7f5d71

private def valid (n a s w : Nat) : Nat → Bool
  | 0 => decide (6≤n)
  | t+1 =>
    Fringe.check n a s (Fringe.promotions w) (Fringe.mask w) &&
    valid (n-2+Fringe.promotions w) (update 1 a) (Fringe.mask w) (w >>> 68) t

variable {x : Row} {j : Int} {q : Bool} {n a s w r : Nat}

private theorem seen (h : Fringe.Reach x j n a s) (ok : valid n a s w r=true) :
    Has (Ruler.frame x r) j 6 (evolve a r) := by
  induction r generalizing x a s w n with
  | zero =>
    rw [valid,decide_eq_true_eq] at ok
    rw [Ruler.origin,evolve]
    exact fun i hi => h.known i (by omega)
  | succ r ih =>
    rw [valid,Bool.and_eq_true] at ok
    rw [show r+1=1+r by omega,Ruler.add,show 1+r=r+1 by omega,evolve]
    exact ih (Fringe.advance h ok.1) ok.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem extra (q : Bool) :
    valid 46 (Quad.Glider.Courier.mark q) (ones 64) (schedule q) 31=true := by
  decide +revert +kernel

theorem upper (h : Quad.Glider.Courier.Port x j q) :
    Has (Ruler.frame x 32) j 4 (evolve (Quad.Glider.Courier.mark q) 32) := by
  have a := seen (Fringe.begin h) (extra q)
  rw [show 32=31+1 by decide,Ruler.add]
  exact after a 1 (by decide)

private theorem bits (b q : Bool) :
    (evolve (join 1 48 (bundle b false (b ^^ q))
      (evolve (Quad.Glider.Courier.mark q) 32)) 2).testBit 46=((!q) && b) := by
  decide +revert +kernel

theorem output (b : Bool) (k : At x j (copy b)) (h : Quad.Glider.Courier.Port x j q) :
    Ruler.frame x 34 (j-2)=((!q) && b) := by
  have a : Has (Ruler.frame x 32) (j-48+↑(48:Nat)) 4
      (evolve (Quad.Glider.Courier.mark q) 32) := by
    rw [show j-48+↑(48:Nat)=j by omega]
    exact upper h
  have z := after ((k.written h).append a) 2 (m:=48) (by decide)
  have v := z 46 (by decide)
  rw [←Ruler.add,show j-48+↑(46:Nat)=j-2 by omega] at v
  exact v.symm.trans (bits b q)

end Rule30.ForwardLoom.B67.Parity
