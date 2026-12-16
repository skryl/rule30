import Rule30.FlareInverterChain

/-! In the reference branch every inverter transmits a change
of the original contact. The source elsewhere is not modified. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n d k : Nat}

def changed (x : Row) (t : Nat) (i : Int) (d : Nat) :=
  Quiet.Beam.veto (plate x t i d) t (place t d)

theorem untouched (x : Row) (t : Nat) (i : Int) (d u : Nat)
    (l : j<place t d-↑u) :
    run (changed x t i d) u j=run (plate x t i d) (t+u) j := by
  induction u generalizing j with
  | zero => rw [run,Nat.add_zero,changed,Quiet.Beam.veto,if_neg (by omega)]
  | succ u ih =>
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      ih (by omega),ih (by omega),ih (by omega)]

theorem passes (x : Row) (t : Nat) (i : Int) (h : u≤d) :
    run (changed x t i d) u (place t d-↑u)=
      (!run (plate x t i d) (t+u) (place t d-↑u)) := by
  induction u with
  | zero => simp [run,changed,Quiet.Beam.veto]
  | succ u ih =>
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      show place t d-↑(u+1:Nat)=place t d-↑u-1 by omega,Int.sub_add_cancel,
      untouched _ _ _ _ _ (by omega),untouched _ _ _ _ _ (by omega),
      ih (by omega),gate x t i (show u<d by omega)]
    simp [localRule]

theorem flipped (x : Row) (t : Nat) (i : Int) (d : Nat) :
    Column.detects (run (changed x t i d) d) ↔ ¬Column.detects (plate x t i d) := by
  have f : place t d-↑d=Pin.place (t+d) := by unfold place;omega
  have g := Pin.cover (prepare x t i d) (t+d) (i-↑d)
  rw [←plate] at g
  have q : Pin.Port (run (changed x t i d) d) (Pin.place (t+d)) := by
    constructor
    · intro j l
      rw [untouched _ _ _ _ _ (by omega)]
      exact g.1 _ l
    rw [←g.2]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases z : j<9
    · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,untouched _ _ _ _ _ (by omega)]
    have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r)]
  have z := passes x t i (Nat.le_refl d)
  rw [f] at z
  rw [Pin.listen q (Pin.ready _) (by unfold Pin.place;omega),
    z,endBit,detects]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
