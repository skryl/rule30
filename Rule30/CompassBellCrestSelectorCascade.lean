import Rule30.CompassBellCrestSelectorNextSwitch

/-!
A two-bit word supplies a fresh command just below a signal ray.
Both fields are loaded at time zero. The prefix through the current
result determines a polarity and an exchange of the two fields.
-/
namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

def Above (x y : Row) (j : Int) := ∀ i≥j,x i=y i

def trail (x : Row) (j : Int) : Nat → Bool
  | 0 => false
  | t+1 => trail x j t ^^ !(frame x t j)

def request (x : Row) (j : Int) (t : Nat) := frame x t j ^^ trail x j t

structure Delta (x y : Row) (j : Int) (a b : Bool) : Prop where
  same : Above x y j
  low : x (j-2)=(y (j-2) ^^ b)
  high : x (j-1)=(y (j-1) ^^ (a ^^ b))

variable {x y : Row} {j : Int} {a b : Bool}

theorem Above.later (h : Above x y j) (t : Nat) :
    Above (frame x t) (frame y t) j := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact h
  | succ t ih =>
    intro i hi
    rw [advance,advance,ih _ hi,ih _ (by omega),ih _ (by omega)]

theorem Above.read (h : Above x y j) (t : Nat) : trail x j t=trail y j t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [trail,trail,ih,h.later t _ (by omega)]

theorem Above.request (h : Above x y j) (t : Nat) :
    Cascade.request x j t=Cascade.request y j t := by
  rw [Cascade.request,Cascade.request,h.read,h.later t _ (by omega)]

theorem Above.change (h : Above x y (j+1)) (t : Nat) :
    frame x t j=(frame y t j ^^ (x j ^^ y j)) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact (show ∀ a b : Bool,a=(b ^^ (a ^^ b)) by decide) _ _
  | succ t ih =>
    rw [advance,advance,ih,h.later t _ (by omega),h.later t _ (by omega)]
    exact (show ∀ f g u d : Bool,localRule (f ^^ d) g u=(localRule f g u ^^ d)
      by decide) _ _ _ _

theorem Delta.highAt (h : Delta x y j a b) (t : Nat) :
    frame x t (j-1)=(frame y t (j-1) ^^ (a ^^ b)) := by
  have p : Above x y (j-1+1) := by rw [show j-1+1=j by omega];exact h.same
  rw [p.change t,h.high]
  rw [show ∀ u v : Bool, ((u ^^ v) ^^ u)=v by decide]

theorem Delta.lowAt (h : Delta x y j a b) (t : Nat) :
    frame x t (j-2)=(frame y t (j-2) ^^ b ^^ ((a ^^ b) && trail x j t)) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin,trail];simpa using h.low
  | succ t ih =>
    rw [advance,advance,show j-2+1=j-1 by omega,show j-2+2=j by omega,
      ih,h.highAt,trail,h.same.later t j (by omega)]
    exact (show ∀ f g u b e p : Bool,
      localRule (f ^^ b ^^ (e && p)) (g ^^ e) u=
        (localRule f g u ^^ b ^^ (e && (p ^^ !u))) by decide) _ _ _ _ _ _

theorem Delta.effect (h : Delta x y j a b) (t : Nat) :
    frame x (t+1) (j-2)=(frame y (t+1) (j-2) ^^ action a b (request x j t)) := by
  rw [h.lowAt,request,trail]
  exact (show ∀ f a b p r : Bool,
    (f ^^ b ^^ ((a ^^ b) && (p ^^ !r)))=(f ^^ action a b (r ^^ p)) by decide) _ _ _ _ _

end Rule30.HiddenTile.Selector.Cascade
