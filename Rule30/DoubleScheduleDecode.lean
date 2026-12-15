import Rule30.DoubleSchedule

/-! Recover the original controller's input from two signed dates. -/
namespace Rule30.Double.State

def restore (a : Fin 16) (i j : Int) : State := Mask.restore Mask.base a i j

@[simp] theorem restore_a (a : Fin 16) (i j : Int) :
    (restore a i j).a=a := rfl

theorem restore_dates (a : Fin 16) (i j : Int) :
    ((restore a i j).atTime i).b=0 ∧ ((restore a i j).atTime j).c=0 :=
  Mask.restore_dates Mask.base a i j

theorem restore_eq (s : State) (i j : Int)
    (hb : (s.atTime i).b=0) (hc : (s.atTime j).c=0) :
    restore s.a i j=s := Mask.restore_eq Mask.base s i j hb hc

theorem joint_interval (s : State) (i : Int) :
    (s.atTime i).tag=3 ↔ max s.firstB s.firstC ≤ i ∧ i ≤ min s.lastB s.lastC :=
  Mask.joint_interval Mask.base s i

def jointAtOrAfter (s : State) (d : Int) : Bool := Mask.jointAtOrAfter Mask.base s d

theorem jointAtOrAfter_iff (s : State) (d : Int) :
    s.jointAtOrAfter d=true ↔ ∃ t ≥ d, (s.atTime t).tag=3 :=
  Mask.jointAtOrAfter_iff Mask.base s d

theorem joint_future (s : State) :
    s.jointAtOrAfter 0=true ↔ ∃ n : Nat, (iterateSource next s n).tag=3 :=
  Mask.joint_future Mask.base s

end Rule30.Double.State
