import Rule30.CompassBellCrestSelectorCarryFlow

namespace Rule30.HiddenTile.Selector.Cascade

variable (x y : Row) (t : Nat)

def select (u : Tape) (b : Bool) :=
  decide (state x (u++[(false,b)]) t=state y (u++[(false,b)]) t)

def push (u : Tape) (b : Bool) := u++[(select x y t u b,b)]

def route (u : Tape) : List Bool → Tape
  | [] => u
  | b::v => route (push x y t u b) v

theorem fresh (u : Tape) (b : Bool) (e : state x u t≠state y u t) :
    state x (push x y t u b) t≠state y (push x y t u b) t := by
  unfold push select
  by_cases p : state x (u++[(false,b)]) t=state y (u++[(false,b)]) t
  · rw [decide_eq_true p]
    intro h
    have z := exchange x u b t
    rw [p,h,exchange] at z
    exact e ((show ∀ f g b : Bool,(g ^^ b)=(f ^^ b) → f=g by decide) _ _ _ z)
  rw [decide_eq_false p]
  exact p

theorem stays (u : Tape) (v : List Bool) (e : state x u t≠state y u t) :
    state x (route x y t u v) t≠state y (route x y t u v) t := by
  induction v generalizing u with
  | nil => exact e
  | cons b v ih => exact ih _ (fresh _ _ _ _ _ e)

theorem complete (u : Tape) (v : List Bool) :
    (route x y t u v).map Prod.snd=u.map Prod.snd++v ∧
      (route x y t u v).length=u.length+v.length := by
  induction v generalizing u with
  | nil => simp [route]
  | cons b v ih =>
    rw [route]
    have f := ih (push x y t u b)
    rw [f.1,f.2]
    simp [push,Nat.add_assoc,Nat.add_comm 1 v.length]

theorem append (u : Tape) (v z : List Bool) :
    route x y t u (v++z)=route x y t (route x y t u v) z := by
  induction v generalizing u with
  | nil => rfl
  | cons b v ih => exact ih _

theorem suffix (u : Tape) (v : List Bool) : ∃q,route x y t u v=u++q := by
  induction v generalizing u with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons b v ih =>
    obtain ⟨q,r⟩ := ih (push x y t u b)
    rw [route,r,push,List.append_assoc]
    exact ⟨_,rfl⟩

end Rule30.HiddenTile.Selector.Cascade
