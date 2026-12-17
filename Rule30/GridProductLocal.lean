import Rule30.GridWireLimits

/-!
A three-tick operation at one fixed site. For every setting of the
two eastern controls there is a product of two incoming operands. The
previous result changes at least one of the two controls. Which
western cell can switch that dependence is known before either
operand appears at the observed site.
-/
namespace Rule30.Grid.Product
open DelayWord (replace)

/-- In west to east order the first five cells are d,c,b,a,u.
The OR of the final two eastern cells supplies v. -/
def gate (u v a b c d : Bool) : Bool :=
  match u,v with
  | false,false => d ^^ !((b ^^ !a) && (c ^^ !a))
  | true,false => d ^^ (b && (c ^^ !a)) ^^ a
  | false,true => d ^^ !(b && (c ^^ !a))
  | true,true => d ^^ ((b ^^ a) && !c) ^^ a

/-- The exact dependence of the write on the old center bit. -/
def enabled (u v b c : Bool) : Bool :=
  match u,v with
  | false,false => !(b ^^ c)
  | true,false => !b
  | false,true => b
  | true,true => c

def active (x : Row) := enabled (x 2) (x 3 || x 4) (x 0) (x (-1))
def select (u v : Bool) : Nat := if u=v then 1 else 0
def offset (x : Row) := select (x 2) (x 3 || x 4)
def change (x : Row) := replace x 1 (!x 1)

theorem third (x : Row) :
    run x 3 1=gate (x 2) (x 3 || x 4) (x 1) (x 0) (x (-1)) (x (-2)) := by
  have f : ∀ d c b a u v r,
      localRule (localRule (localRule d c b) (localRule c b a) (localRule b a u))
        (localRule (localRule c b a) (localRule b a u) (localRule a u v))
        (localRule (localRule b a u) (localRule a u v) (localRule u v r))=
        gate u (v || r) a b c d := by decide
  exact f _ _ _ _ _ _ (x 4)

/-- For every fixed old result, taking the XOR over the four choices
of the two control bits leaves 1, irrespective of the target. -/
theorem nonlinear (u v a b c d : Bool) :
    (gate u v a b c d ^^ gate u v a (!b) c d ^^
      gate u v a b (!c) d ^^ gate u v a (!b) (!c) d)=true := by
  exact (show ∀ u v a b c d : Bool,
    (gate u v a b c d ^^ gate u v a (!b) c d ^^
      gate u v a b (!c) d ^^ gate u v a (!b) (!c) d)=true by decide) _ _ _ _ _ _

theorem choice (u v a b c d : Bool) :
    gate u v (!a) b c d=(gate u v a b c d ^^ enabled u v b c) := by
  exact (show ∀ u v a b c d : Bool,
    gate u v (!a) b c d=(gate u v a b c d ^^ enabled u v b c) by decide) _ _ _ _ _ _

/-- Intervening only on the old center changes the result exactly
when the generated controls enable that link. -/
theorem switches (x : Row) :
    run (change x) 3 1=(run x 3 1 ^^ active x) := by
  rw [third,third,active,←choice]
  rfl

theorem offset_bound (x : Row) : offset x≤1 := by
  unfold offset select
  split <;> decide

theorem selector {x y : Row} (h : Rightmost x y (-↑(offset x))) :
    active y= !active x ∧ offset y=offset x := by
  have b := offset_bound x
  have u := h.2 2 (by omega)
  have v := h.2 3 (by omega)
  have r := h.2 4 (by omega)
  have z : offset y=offset x := by rw [offset,offset,u,v,r]
  refine ⟨?_,z⟩
  by_cases e : x 2=(x 3 || x 4)
  · have q : offset x=1 := by rw [offset,select,if_pos e]
    rw [q] at h
    have l : x 0=y 0 := h.2 _ (by decide)
    have g : x (-1)≠y (-1) := h.1
    rw [active,active,←u,←v,←r,e,l]
    exact (show ∀ a b c d : Bool,c≠d → enabled a a b d= !enabled a a b c
      by decide) _ _ _ _ g
  have q : offset x=0 := by rw [offset,select,if_neg e]
  rw [q] at h
  have g : x 0≠y 0 := h.1
  rw [active,active,←u,←v,←r]
  exact (show ∀ a b u v c d : Bool,a≠b → u≠v → enabled a b v d= !enabled a b u c
    by decide) _ _ _ _ _ _ e g

end Rule30.Grid.Product
