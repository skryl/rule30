import Rule30.TrackSpoolSpindleAxleStationTrace
import Rule30.HiddenTileRestartInverse

/-!
The cap depends on the clock and the cutoff alone. Its boundary is
strictly west of every cell the detector can sample before the cutoff.
In the silent case it leaves an alternating half-line ending in a high
at site zero. This keeps that site high regardless of all later arrivals.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open HiddenTile (Strip)
open HiddenTile.Restart (Past Bar under realized)
open Watch.Four.Rail (Same)
open Ruler (frame background)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def wall : Row := fun j => decide (j%2=0)
def drive (r t : Nat) :=
  (run clock t (↑t-↑r)).toNat+2*(run clock t (↑t-↑r+1)).toNat
def close (r : Nat) (y : Row) : Row := fun i =>
  if i< -↑r then under (drive r) 0 r wall i else y i

def reports (x : Row) := ∃t,hit x t
def Quiet (y : Row) (r : Nat) :=
  (∀t,t≤r → ∀i : Int,i≤0 → run y t i=run clock t i) ∧ run y r 0=true

variable {x y : Row} {r t T n L : Nat} {i : Int} {b : Bool}

theorem past (r : Nat) (y : Row) : Past (close r y) (-4*↑r) := by
  have a : Past wall 0 := fun _ _ => rfl
  intro j l
  rw [close,if_pos (by omega)]
  exact a.underneath (j:=0) (by omega) (drive r) r j (by omega)

theorem front (d : ↑t-↑r≤i) : run (close r y) t i=run y t i := by
  apply light_cone
  intro j l _
  exact if_neg (by omega)

theorem pass (h : hit y t) (e : t+3≤r) : hit (close r y) t := by
  rw [hit,front (by omega),front (by omega),front (by omega),front (by omega)]
  exact h

theorem Quiet.pair (h : Quiet y r) (d : t<r) :
    Strip (frame (close r y) t) (-↑r) 2 (drive r t) := by
  intro j l
  rw [frame,front (by omega),h.1 _ (by omega) _ (by omega),drive]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rw [show -↑r+↑(0:Nat)+(↑t:Int)=↑t-↑r by omega]
    exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  rw [show -↑r+↑(1:Nat)+(↑t:Int)=↑t-↑r+1 by omega]
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem Quiet.ends (h : Quiet y r) : Past (run (close r y) r) 1 := by
  intro j l
  by_cases a : j=0
  · rw [a,front (by omega),h.2];decide
  have z := realized (t:=0) (j:=0) (d:=r) (x:=close r y) (c:=drive r) (y:=wall)
    (fun i l => if_pos (by omega)) (fun k l=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact h.pair l) j (by omega)
  rwa [Nat.zero_add] at z

theorem Quiet.fixed (h : Quiet y r) (l : r≤t) : run (close r y) t 0=true := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have a : Bar (run (close r y) r) 0 (-↑u) 0 := fun j _ e=>h.ends j (by omega)
  rw [run_add]
  simpa only [Nat.zero_add] using a.move (by decide) u 0 (by omega) (by omega)

theorem Quiet.never (h : Quiet y r) : ¬reports (close r y) := by
  rintro ⟨u,z⟩
  by_cases e : r≤u+3
  · exact Bool.noConfusion ((h.fixed e).symm.trans z.2.2.2)
  have a (k : Nat) (l : k≤r) : run (close r y) k 0=run clock k 0 :=
    (front (by omega)).trans (h.1 k l 0 (by decide))
  rw [hit,a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega)] at z
  exact silent _ z

def instrument (x : Row) (T n : Nat) := close (cutoff T n) (seat x T n)

theorem detector (g : Beats T) (u : Same x background (-↑(22*T:Nat)))
    (h : Launch (frame x T) 0 L (!b)) (n : Nat) :
    reports (instrument x T n) ↔ b=true := by
  cases b
  · have a : Quiet (seat x T n) (cutoff T n) :=
      ⟨fun t l i e => rhythm g u h n i e l,lit g h n⟩
    exact iff_of_false a.never (by decide)
  exact iff_of_true ⟨_,pass (alarm g h n) (by unfold cutoff;omega)⟩ rfl

end Rule30.TrackSpool.Spindle.Axle.Station
