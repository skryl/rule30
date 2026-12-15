import Rule30.CompassBellCrestTempoFieldTapEffect

/-! Install the Field interface at a selected tick. From the raw
tap eastward the entire supplied ray history is retained. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Quick.Seven.Library.Steer.Back (repair restore)

def destination (x : Row) (t n : Nat) (p e : Bool) : Row := fun i =>
  if i<Key.tap n+2 then Tap.wire n 3 i
  else if i<Key.tap n+13 then (Tap.pad p e).testBit (i-(Key.tap n+2)).toNat
  else run x t i

def load (x : Row) (t n : Nat) (p e : Bool) :=
  repair x t (Key.tap n+12) (destination x t n p e)

variable (x : Row) (t n : Nat) (p e : Bool)

theorem reaches :
    run (load x t n p e) t=destination x t n p e ∧
    ∀u≤t,∀i>Key.tap n+12-↑t+↑u,run (load x t n p e) u i=run x u i := by
  apply restore
  intro i hi
  rw [destination,if_neg (by omega),if_neg (by omega)]

theorem saved (u : Nat) (i : Int) (l : Key.tap n+13-↑t+↑u≤i) :
    run (load x t n p e) u i=run x u i := by
  induction u generalizing i with
  | zero => exact (reaches x t n p e).2 0 (by omega) _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem routed : Tap.Route (run (load x t n p e) t) n p e := by
  rw [(reaches ..).1]
  constructor
  · intro i hi
    rw [destination,if_pos (by unfold Tap.place at hi;omega)]
  intro i hi
  rw [destination,if_neg (by omega),if_pos (by omega),
    show (Key.tap n+2+↑i-(Key.tap n+2)).toNat=i by omega]

theorem opens : Key.Open (run (load x t n p e) (t+24)) n false := by
  rw [run_add]
  exact (routed ..).result.1

theorem signal : run (load x t n p e) (t+24) (Key.tap n)=
    (!Tap.hit p e (run x t (Key.tap n+13))) := by
  rw [run_add,(routed ..).result.2,saved _ _ _ _ _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
