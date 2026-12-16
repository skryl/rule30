import Rule30.FlareInterceptStation

/-! The Mill packet recurrence applies to arbitrary starts satisfying
the station predicate, including a single defect on a periodic row. -/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

open Mill (slideRun shifted slideWord)
variable {x : Row} {k j : Nat}

theorem inFlight (s : Station x k) (u : 0<j) (l : j≤k) :
    Cut.PulseAt (incoming x k j) 9 true := by
  have a : Cut.PulseAt (run x 22) (base k) false := Cut.Wide.signal s (by decide)
  have b := a.flight (22*j-1)
  rw [←run_add,show 22+26*(22*j-1)=572*j-4 by omega,
    show base k-13*↑(22*j-1:Nat)=9+delta (k-j) by unfold delta base;omega,
    decide_eq_true (by omega : (22*j-1)%2=1),Bool.false_xor] at b
  rw [incoming,Cut.PulseAt,slideWord]
  refine ⟨?_,b.2⟩
  intro q e
  rw [slide,b.1 _ (by omega)]
  congr 1;omega

theorem moves (s : Station x k) (a : Arrival x k) (l : j≤k) :
    Arrival (run x (572*j)) (k-j) := by
  by_cases z : j=0
  · subst j;exact a
  have u : 0<j := by omega
  have p := Cut.contact (inFlight s u l)
  have e := Cut.read p true
  have a := Cut.baseRun (Cut.openWest p) 4
  rw [show Cut.lag true=4 by decide,show Cut.pin true=8 by decide,shifted _ _ u,slide,
    show 8+delta (k-j)=point (k-j) by unfold delta point base;omega] at e
  rw [shifted _ _ u] at a
  refine ⟨?_,e⟩
  intro q b
  let d := delta (k-j)
  have v := a (q-d) (by unfold d delta;unfold point base at b;omega)
  rw [slide,show q-d+delta (k-j)=q by unfold d;omega] at v
  rw [v]
  exact same (by unfold d delta point base;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
