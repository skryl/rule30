import Rule30.Quad.GliderCourier

/-! The same carrier exposes an arbitrary target ray directly to
its traveling bit. Through tick 30 the upper pair of input rays in
the local rule is independent of the bit. At tick 31 it reads 0,q.
The next tick conditionally complements the target. -/
namespace Rule30.Quad.Glider.Courier
open Packet Plan.Packed Ruler

def Port (x : Row) (j : Int) (q : Bool) := Has x j 46 (mark q)

private def schedule : Bool → Nat
  | false => 0xaeaeaeaeaeaeaeae262462446620424460bb13bb13bb13bb13200c4808440840480022c224c4628004c0063d3215263d3215210195218501952185151c01888914018800179625121796251210849084901481849051c958c9914848c90e7d7e5d7e7d7e5d71f7d7b5d7f7d7b5d71fdfdfdfdfdfdfdfd34646044646040442023a323a323a323a32c6c084404680844002726272627262726264c22442648024420363336333633363324040484880404840066c42444668424440bf3abf3abf3abf3a20086048600842486050c158c9904048c90e6d7e457e6d7e4571e7d5a555e7d5a5551e595e594e595e59411796259217962592108491849014818490d9c958c9994858c90
  | true => 0xd988588899085880033b633b633b633b6222c024c0628004c00675265526752655210705258507052585151c158c0914048c006757655667576556107872587078725871d1c150c1914050c1057175717571757172c8c84888884848880ae26ae26ae26ae2620044244440042440012922082129220821110910091108100101191019111910191198881888900818880ba1aba1aba1aba1a200060086000400860c8c148818840488102627262726272627240404048804040480c6c48444468484440a7a6a7a6a7a6a7a620486240202842402008091849010818490d9895889990858890bbbfbbbfbbbfbbbf2a2c6a4c6628484c60e7d7e5d7e7d7e5d71f7d7f5d7f7d7f5d71

private def serves (n a s w : Nat) : Nat → Bool
  | 0 => decide (2≤n)
  | t+1 =>
    Fringe.check n a s (Fringe.promotions w) (Fringe.mask w) &&
    serves (n-2+Fringe.promotions w) (update 1 a) (Fringe.mask w) (w >>> 68) t

variable {x : Row} {j : Int} {q : Bool} {n a s w r t : Nat}

private theorem seen (h : Fringe.Reach x j n a s) (ok : serves n a s w r=true)
    (ht : t≤r) : Has (frame x t) j 2 (evolve a t) := by
  induction r generalizing x a s w n t with
  | zero =>
    rw [serves,decide_eq_true_eq] at ok
    rw [show t=0 by omega,origin,evolve]
    exact fun i hi => h.known i (by omega)
  | succ r ih =>
    rw [serves,Bool.and_eq_true] at ok
    cases t with
    | zero =>
      have b := ok.1
      rw [Fringe.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
      rw [origin,evolve]
      exact fun i hi => h.known i (by omega)
    | succ t =>
      rw [show t+1=1+t by omega,add,show 1+t=t+1 by omega,evolve]
      exact ih (Fringe.advance h ok.1) ok.2 (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem scheduleCheck (q : Bool) :
    serves 46 (mark q) (ones 64) (schedule q) 31=true := by
  decide +revert +kernel

theorem Port.bit (h : Port x j q) : x (j+45)=q := by
  have c : (mark q).testBit 45=q := by cases q <;> decide
  exact (h 45 (by decide)).symm.trans c

theorem Port.drive (h : Port x j q) (ht : t≤31) :
    Has (frame x t) j 2 (evolve (mark q) t) :=
  seen (Fringe.begin h) (scheduleCheck q) ht

/-- Packed evolution in a lower window whose upper two input
rays come from the carrier. -/
def feed (n a : Nat) (q : Bool) : Nat → Nat
  | 0 => a
  | t+1 => update 1 (join 1 n (feed n a q t) (evolve (mark q) t))

theorem Port.lower (h : Port x (j+n) q) (k : Has x j n a) (ht : t≤32) :
    Has (frame x t) j n (feed n a q t) := by
  induction t with
  | zero => rwa [origin,feed]
  | succ t ih =>
    rw [add,feed]
    exact after ((ih (by omega)).append (h.drive (by omega))) 1 (by omega)

private theorem landingCheck (q d : Bool) :
    (feed 1 d.toNat q 31).testBit 0=d ∧
    (evolve (mark q) 31).testBit 0=false ∧ (evolve (mark q) 31).testBit 1=q ∧
    (feed 1 d.toNat q 32).testBit 0=(d ^^ q) := by
  decide +revert +kernel

theorem Port.land (h : Port x j q) :
    frame x 31 (j-1)=x (j-1) ∧ frame x 31 j=false ∧ frame x 31 (j+1)=q ∧
    frame x 32 (j-1)=(x (j-1) ^^ q) := by
  have r : Port x (j-1+↑(1:Nat)) q := by rwa [Int.natCast_one,Int.sub_add_cancel]
  have k : Has x (j-1) 1 (x (j-1)).toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    cases x (j-1) <;> decide
  have a := r.lower k (t:=31) (by decide) 0 (by decide)
  have b := h.drive (t:=31) (by decide) 0 (by decide)
  have c := h.drive (t:=31) (by decide) 1 (by decide)
  have d := r.lower k (t:=32) (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a b d
  obtain ⟨u,v,y,z⟩ := landingCheck q (x (j-1))
  exact ⟨a.symm.trans u,b.symm.trans v,c.symm.trans y,d.symm.trans z⟩

end Rule30.Quad.Glider.Courier
