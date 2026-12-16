import Rule30.FlareTidepoolSchedule

/-! A single on-ray toggle complements the entire later rightmost
ray. Toggling it again restores the original ray without changing
the leftward effects of the intervening dynamics. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
set_option Elab.async false
variable {x : Row} {a i : Int} {u v k : Nat}

theorem wire (x : Row) (u : Nat) (a : Int) (v : Nat) (b : Bool) :
    run (switch x u a b) v (a+↑v)=
      if b then !run x (u+v) (a+↑v) else run x (u+v) (a+↑v) := by
  cases b
  · rw [switch,if_neg (by decide),←run_add]
    rfl
  exact carry x u v a

def SourceRay (x : Row) (u : Nat) (a : Int) (f : Bool) (y : Row) :=
  ∀n, run y n (a+↑n)=if f then run x (u+n) (a+↑n) else !run x (u+n) (a+↑n)

theorem sent (x : Row) (u : Nat) (a : Int) (f : Bool) :
    SourceRay x u a f (switch x u a (!f)) := by
  intro n
  rw [wire];cases f <;> rfl

theorem SourceRay.change {y : Row} {f : Bool} (h : SourceRay x u a f y) (v : Nat) (g : Bool) :
    SourceRay x (u+v) (a+↑v) g (switch y v (a+↑v) (f != g)) := by
  intro n
  rw [wire,show a+↑v+↑n=a+↑(v+n:Nat) by omega,Nat.add_assoc,h]
  cases f <;> cases g <;> simp

theorem SourceRay.read {y : Row} {f : Bool} (h : SourceRay x u a f y)
    (high : run x u a=true) : y a=f := by
  have e := h 0
  simp [run,high] at e
  exact e

theorem SourceRay.start {y : Row} {f : Bool} (h : SourceRay x u a f y)
    (n : Nat) (high : run x (u+n) (a+↑n)=true) : run y n (a+↑n)=f := by
  rw [h,high];cases f <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo
