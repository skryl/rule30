import Rule30.GridRevisitMajorityTiming
import Rule30.HiddenTileRestartInverse

/-!
A fixed detector for all count thresholds. It tests an ordinary high at site −12 followed by a low at site 0 twelve ticks later. The closing patch depends only on the public cutoff and shared clock.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open HiddenTile (Strip)
open HiddenTile.Restart (Past Bar under realized)

variable {x z : Row} {m k t : Nat} {i : Int}

def wall : Row := fun j => decide (j%2=0)
def drive (z : Row) (r t : Nat) :=
  (reference z t (↑t-↑r)).toNat+2*(reference z t (↑t-↑r+1)).toNat
def close (z x : Row) (r : Nat) : Row := fun i =>
  if i< -↑r then under (drive z r) 0 r wall i else station x i
def fires (x : Row) (t : Nat) :=
  Rule30.run x t (-12)=true ∧ Rule30.run x (t+12) 0=false
def rings (x : Row) := ∃t,fires x t

theorem outside (z x : Row) (r : Nat) : Past (close z x r) (-4*↑r) := by
  have a : Past wall 0 := fun _ _ => rfl
  intro i h
  rw [close,if_pos (by omega)]
  exact a.underneath (j:=0) (by omega) (drive z r) r i (by omega)

theorem front {r : Nat} (h : ↑t-↑r≤i) :
    Rule30.run (close z x r) t i=Rule30.run (station x) t i := by
  apply light_cone
  intro j l _
  exact if_neg (by omega)

theorem Ready.hit (a : Ready z x m) (g : m<k) :
    fires (close z x (delay k)) (due m) := by
  have l : due m+12≤delay k := by unfold due delay Post.fire Post.start;omega
  rw [fires,front (by omega),front (by omega)]
  exact a.arrives

theorem Ready.pair (a : Ready z x m) (g : k≤m) (l : t<delay k) :
    Strip (frame (close z x (delay k)) t) (-↑(delay k)) 2 (drive z (delay k) t) := by
  have u : t≤delay m := by unfold delay Post.start at *;omega
  intro j b
  rw [frame,front (by omega),a.track u _ (by omega),drive]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rw [show -↑(delay k)+↑(0:Nat)+(↑t:Int)=↑t-↑(delay k) by omega]
    exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  rw [show -↑(delay k)+↑(1:Nat)+(↑t:Int)=↑t-↑(delay k)+1 by omega]
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem Ready.lock (a : Ready z x m) (g : k≤m) :
    Past (Rule30.run (close z x (delay k)) (delay k)) 1 := by
  intro j l
  by_cases b : j=0
  · rw [b,front (by omega),a.high g];decide
  have h := realized (t:=0) (j:=0) (d:=delay k) (x:=close z x (delay k))
    (c:=drive z (delay k)) (y:=wall)
    (fun i l => if_pos (by omega)) (fun r l=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact a.pair g l) j (by omega)
  rwa [Nat.zero_add] at h

theorem Ready.frozen (a : Ready z x m) (g : k≤m) (l : delay k≤t) :
    Rule30.run (close z x (delay k)) t 0=true := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have b : Bar (Rule30.run (close z x (delay k)) (delay k)) 0 (-↑u) 0 :=
    fun j _ _ => a.lock g j (by omega)
  rw [Rule30.run_add]
  simpa only [Nat.zero_add] using b.move (by decide) u 0 (by omega) (by omega)

theorem Ready.never (a : Ready z x m) (g : k≤m) (t : Nat) :
    ¬fires (close z x (delay k)) t := by
  intro h
  rw [fires] at h
  by_cases e : t+12≤delay k
  · rw [front (by omega),front (by omega),a.still (by unfold delay Post.start at *;omega)] at h
    exact Bool.noConfusion (h.1.symm.trans h.2)
  exact Bool.noConfusion ((a.frozen g (by omega : delay k≤t+12)).symm.trans h.2)

theorem Ready.threshold (a : Ready z x m) (k : Nat) :
    rings (close z x (delay k)) ↔ m<k := by
  constructor
  · rintro ⟨t,h⟩
    exact Nat.lt_of_not_ge (fun e => a.never e t h)
  exact fun g => ⟨_,a.hit g⟩

end Rule30.Grid.Revisit.Majority
