import Rule30.WatchHeadCanalDualBoard

/-! The modified lower half-line supports a complete raw fast
clock of the same period and age. Its marked head tap is the
one used by the physical aperture on both positive histories. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)
open Flare (Focus.age)
set_option maxRecDepth 4500

variable (n : Nat) (a b : Bool)

theorem base : Flare.Base (start n a b) (Flare.site 0) 47 :=
  (calibrated n a b).armed.1

def clock : Clock where
  x := start n a b
  d := summit n
  P := (ref n).P
  E := entry n a b
  H := by
    intro i hi
    have h := (bounds n).2
    rw [trace _ _ _ _ _ (by omega),upper _ _ _ _ (by omega)]
    exact (Flare.Focus.age (ref n) (entry n a b)).H _
      (by change (ref n).d≤_;unfold summit at hi;omega)
  B k := (summit n-Flare.inspect (Flare.site 0) (2^(1+k))).toNat
  L k := by
    obtain ⟨r,s⟩ := bounds n
    have g := Flare.interior (Flare.site 0) (2^(1+k))
    rw [period,show 2=2^1 from rfl,←Nat.pow_add,
      show summit n-↑(summit n-Flare.inspect (Flare.site 0) (2^(1+k))).toNat=
        Flare.inspect (Flare.site 0) (2^(1+k)) by omega]
    exact (base n a b).changed _

theorem selected : (clock n a b).tap (address n+1)=startRay n := by
  apply Rightmost.unique ((clock n a b).change (address n+1))
  have z := (Flare.Focus.age (ref n) (entry n a b)).change (address n+1)
  rw [Flare.Focus.location] at z
  change Rightmost (frame (start n a b) ((ref n).P*2^(address n+1)))
    (start n a b) (startRay n)
  constructor
  · rw [trace _ _ _ _ _ (by omega),upper _ _ _ _ (by omega),
      show startRay n+delta n=(ref n).tap (address n+1) by unfold delta ray;omega]
    exact z.1
  intro i hi
  rw [trace _ _ _ _ _ (by omega),upper _ _ _ _ (by omega)]
  exact z.2 _ (by unfold delta ray;omega)

theorem table (k : Nat) :
    (clock n a b).table k (start n a b)=(ref n).table k (ref n).x := by
  apply Eq.trans _ (Flare.Focus.agedTable (ref n) (entry n a b) k)
  unfold Clock.table
  congr 1
  funext i
  change frame (start n a b) ((ref n).P-1) (summit n+1+↑i.val)=_
  have := (bounds n).2
  rw [trace _ _ _ _ _ (by omega),
    show summit n+1+↑i.val+delta n=(ref n).d+1+↑i.val by unfold summit;omega]
  rfl

theorem rawClock : (clock n a b).Loaded program :=
  (table n a b _).trans (loaded n)

theorem location : (clock n a b).tap (address n+1)+↑(date n a)=spot n a := by
  rw [selected];rfl

theorem entrance : (clock n a b).E=launch 0 (raw n a b) := rfl
theorem tick : (clock n a b).P=2 := rfl

end Rule30.Cable.Dual
