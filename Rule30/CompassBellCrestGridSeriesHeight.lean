import Rule30.CompassBellCrestGridSeriesChoice

/-!
The physical bands for successive heights are strictly separated.
The final sentinel is always present at the same end of a band.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

theorem wider (h : Nat) {m n p q : Nat} (a : m≤p) (b : n≤q) :
    cap h m n≤cap h p q := by
  induction h generalizing n q with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [cap,cap]
    have := ih (n:=2*n) (q:=2*q) (by omega)
    omega

theorem more (h : Nat) : epoch h/36+(1+3*2^h)≤epoch (h+1)/36 := by
  have z := wider h (m:=2*2^h) (p:=2*2^(h+1)) (n:=1) (q:=2)
    (by rw [Nat.pow_succ 2];omega) (by decide)
  unfold epoch Split.Input.fuel
  rw [cap,Nat.mul_one]
  rw [Nat.pow_succ 2] at *
  have := Nat.pow_pos (show 0<3 by decide) (n:=h)
  omega

theorem nextBand (h : Nat) : port h (top h)<port (h+1) 0 := by
  have a := Nat.mul_le_mul_left (2^h) (more h)
  have b := Nat.mul_le_mul_left (1+3*2^h) (show top h≤2^h by unfold top;have := Nat.two_pow_pos h;omega)
  have c := Nat.mul_pos (Nat.two_pow_pos h) (show 0<epoch (h+1)/36 by have := more h;omega)
  rw [Nat.mul_add,Nat.mul_comm (2^h) (1+3*2^h)] at a
  unfold port
  rw [Nat.pow_succ',Nat.mul_zero,Nat.mul_assoc 2]
  omega

theorem separated {h k : Nat} (l : h<k) : port h (top h)<port k 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|e
    · exact Nat.lt_trans (ih e) (Nat.lt_of_le_of_lt (increasing k (Nat.zero_le _)) (nextBand k))
    subst k;exact nextBand _

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port increasing separated)

def tip (h : Nat) := sensor h (lastSlot h)

theorem upper (a : Bank) (i : Nat) (e : i∈sites a) : i≤port a.h (lastSlot a.h) := by
  obtain ⟨u,s,rfl⟩ := List.mem_map.mp e
  have g := u.left
  rw [a.uniformStages u s] at g
  exact increasing _ (by unfold lastSlot Bell.Crest.Scan.Split.Grid.Series.top;omega)

theorem endOf (a : Bank) : Rightmost (layout a) base (tip a.h) := by
  have q : tip a.h∈(sites a).map (secondPort .gt) := (visible a _).mpr (.inl rfl)
  constructor
  · rw [layout,ridge,if_pos (.inr q)];simp
  intro i l
  rw [layout,ridge,if_neg]
  have g : first a≤port a.h (lastSlot a.h) := increasing _ a.bound
  change origin (port a.h (lastSlot a.h))+61<i at l
  rintro (e|e)
  · change i=origin (first a)+55 at e
    unfold origin at *;omega
  obtain ⟨v,u,e⟩ := List.mem_map.mp e
  have := upper a v u
  change origin v+61=i at e
  unfold origin at *;omega

theorem higher {h k : Nat} (e : h<k) : tip h<tip k := by
  have q := Nat.lt_of_lt_of_le (separated e) (increasing k (Nat.zero_le (lastSlot k)))
  unfold tip sensor secondPort origin lastSlot at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
