import Rule30.CopperGuardHarborPortSingle

/-! Both possible values at site 54 have certified traces.
The remaining right half is wholly unconstrained. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}

namespace Single

variable {b : Bool}


def long (v : Nat) := decide (v=34)

theorem bits (h : Ready x) :
    word x 44 10=6+16*data x := by
  have e : x 44=false := h 44 (by decide)
  have f : x 45=true := h 45 (by decide)
  have g : x 46=true := h 46 (by decide)
  have r : x 47=false := h 47 (by decide)
  rw [word,word,word,word]
  change (x 44).toNat+2*((x 45).toNat+2*((x 46).toNat+2*((x 47).toNat+2*data x)))=_
  rw [e,f,g,r,Bool.toNat_true,Bool.toNat_false]
  omega

set_option maxHeartbeats 5000000 in
private theorem table : ∀v : Fin 64,fail v.val → ∀j : Fin 2,
    (path (long v.val) 0 (finish (long v.val))).testBit (6+16*v.val+1024*j.val)=true := by
  unfold fail
  decide +kernel

theorem forced (h : Ready x) (e : fail (data x)) :
    ∀i≤finish (long (data x)),run x i 44=tone (long (data x)) i := by
  have q : word x 44 11%1024=word x 44 10 := Center.Reverse.crop x 44 10
  have r : word x 44 11<2048 := short _ _ _
  rw [bits h] at q
  have u := table ⟨data x,short _ 48 6⟩ e ⟨word x 44 11/1024,by omega⟩
  dsimp only at u
  rw [show 6+16*data x+1024*(word x 44 11/1024)=word x 44 11 by omega] at u
  have y : Rim x 0 := fun i l => h i (by omega)
  simpa only [Nat.zero_add] using sound y (Nat.zero_add _) u

theorem along (q : Passes x k) (h : Ready x) (v : t<20*k) :
    run x t 44=normal t := by
  obtain ⟨j,i,l,w⟩ : ∃j i,i<20 ∧ t=20*j+i := ⟨t/20,t%20,by omega,by omega⟩
  have y := q j (by omega)
  have a : Passes x j := fun s m => q _ (by omega)
  have b := a.restored h
  unfold hold at y
  rw [w,run_add,show normal (20*j+i)=normal i by unfold normal;rw [show (20*j+i)%20=i%20 by omega]]
  exact (b.before (t:=i) (by omega) (by omega) i (by omega) 44 (by decide)).trans (base _ l).2


end Single

end Port

end Rule30.Copper.GuardHarbor
