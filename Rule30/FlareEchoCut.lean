import Rule30.FlareTidepoolEdited

/-! Split a release into its entire western wake and the surviving
rightmost bit. A loss experiment makes a single finite intervention
at the later tick. The two portions are selectable independently. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m k r v : Nat} {w b : Bool}

def switch (x : Row) (u : Nat) (a : Int) (drop : Bool) :=
  if drop then Quiet.Beam.veto x u a else run x u

/-- If w is false, the half west of the rightmost bit is replaced by
the counterfactual trace with the first release absent. If b is false,
toggle the rightmost bit itself. No other change is made. -/
def cut (x : Row) (u v : Nat) (a : Int) (w b : Bool) : Row := fun j =>
  if j<a+↑v then run (switch x u a (!w)) v j else switch x (u+v) (a+↑v) (!b) j

theorem switch_cell (x : Row) (u : Nat) (a : Int) (drop : Bool) :
    switch x u a drop a=if drop then !run x u a else run x u a := by
  cases drop <;> simp [switch,Quiet.Beam.veto]

theorem switch_rest (x : Row) (u : Nat) (drop : Bool) (h : j≠a) :
    switch x u a drop j=run x u j := by
  cases drop <;> simp [switch,Quiet.Beam.veto,h]

theorem beyond (x : Row) (u v : Nat) (drop : Bool) (l : a+↑v<j) :
    run (switch x u a drop) v j=run x (u+v) j := by
  rw [run_add]
  apply light_cone
  intro p h g
  exact switch_rest _ _ _ (by omega)

theorem carry (x : Row) (u v : Nat) (a : Int) :
    run (switch x u a true) v (a+↑v)=(!run x (u+v) (a+↑v)) := by
  induction v with
  | zero => simp [run,switch_cell]
  | succ v ih =>
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      show a+↑(v+1:Nat)=a+↑v+1 by omega,Int.add_sub_cancel,ih,
      beyond _ _ _ _ (by omega),beyond _ _ _ _ (by omega)]
    simp [localRule]

theorem east (x : Row) (u v : Nat) (a : Int) (w b : Bool) (l : a+↑v<j) :
    cut x u v a w b j=run x (u+v) j := by
  rw [cut,if_neg (by omega),switch_rest _ _ _ (by omega)]

theorem farWest (x : Row) (u v : Nat) (a : Int) (w b : Bool) (l : j<a-↑v) :
    cut x u v a w b j=run x (u+v) j := by
  rw [cut,if_pos (by omega),run_add]
  apply light_cone
  intro p h g
  exact switch_rest _ _ _ (by omega)

theorem wake (x : Row) (u v : Nat) (a : Int) (b : Bool) (l : j<a+↑v) :
    cut x u v a false b j=run (Quiet.Beam.veto x u a) v j := by
  rw [cut,if_pos l]
  rfl

theorem ray (w b : Bool) (h : run x (u+v) (a+↑v)=true) :
    cut x u v a w b (a+↑v)=b := by
  rw [cut,if_neg (by omega),switch_cell,h]
  cases b <;> rfl

theorem ordinary (x : Row) (u v : Nat) (a : Int) :
    cut x u v a true true=run x (u+v) := by
  funext j
  simp [cut,switch,run_add]

theorem realize (x : Row) (u v : Nat) (a : Int) (w b : Bool) :
    cut x u v a w b=switch (switch x u a (!w)) v (a+↑v) (w != b) := by
  funext j
  rcases Int.lt_trichotomy j (a+↑v) with l|e|l
  · rw [cut,if_pos l,switch_rest _ _ _ (by omega)]
  · subst j
    rw [cut,if_neg (by omega),switch_cell,switch_cell]
    cases w
    · rw [Bool.not_false,carry]
      cases b <;> simp
    cases b <;> simp [switch,run_add]
  rw [east _ _ _ _ _ _ l,switch_rest _ _ _ (by omega),beyond _ _ _ _ l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
