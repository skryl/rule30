import Rule30.ForwardLoomBendWheel

/-! A complete stationary turn. Ivy first consumes the old head.
A short eastward flight compensates for the displacement of the
receiver. The last eleven ticks store the arriving item. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile
open HiddenTile.Willow (Slot pair encode older newer)
open HiddenTile.Twig (Map Strike)
open HiddenTile.Fir (view)
open Two.Feedback.Five (Held)

def period : Nat := 206750
def intake : Nat := 206739
def cargo (y : Row) := Ivy.loader 1034 inject (entry y)
def tape (m : Map) (y : Row) := Ivy.turn m (cargo y)
def Turn (x : Row) (i : Slot) (m : Map) (y : Row) := Held x (tape m y) (encode i)
def Admission (x : Row) (i : Slot) (y : Row) :=
  Dock x (older i) y ∧ x 12=(!newer i)

variable {x y z : Row} {i : Slot} {m : Map} {j : Int} {r : Bool} {d k : Nat}

theorem entrySame (h : ∀ a,j+30≤a → a<0 → x a=y a) :
    entry x j=entry y j := by
  rw [entry,entry]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro a u v
    rw [view,view,lower,lower]
    apply Birch.sameUnder _ _ _ _ (by omega)
    intro b p q
    exact h _ (by omega) q
  rfl

theorem tapeSame (m : Map) (l : j<0) (h : ∀ a,j+206750≤a → a<0 → x a=y a) :
    tape m x j=tape m y j := by
  apply Ivy.turnSame _ l
  intro a u v
  apply Ivy.loaderSame _ v
  intro b p q
  apply entrySame
  intro c r s
  exact h _ (by omega) s

theorem Turn.home (g : Turn x i m y) : Ivy.Home x i m (cargo y) := g

theorem leg (h : Held z (cargo y) (encode i)) :
    Admission (run z 11794) i y := by
  have e : Ivy.Flight z 1034 i inject (entry y) := ⟨by decide,h⟩
  have w : Emitting (view (run z 11786) 11) i y := e.moved
  have a : delivery (view (run z 11786) 11)=run z 11794 := by
    funext j
    rw [delivery,Fir.view_run,←run_add,view,view,show (11:Int)+(-11+j)=j by omega]
  have b := w.output
  rwa [a] at b

theorem Turn.admit (g : Turn x i m y) : Admission (run x intake) (m i) y := by
  rw [show intake=Ivy.period+11794 by decide,run_add]
  exact leg g.home.output

theorem Admission.values (h : Admission x i y) : x 7=older i ∧ x 12=(!newer i) :=
  ⟨h.1.old,h.2⟩

theorem Admission.receive (h : Admission x i y) : Held (run x 11) y (encode i) := by
  have a := h.1.receive
  rwa [h.2,Bool.not_not,Twig.pair.restore] at a

theorem Turn.finish (g : Turn x i m y) : Held (run x period) y (encode (m i)) := by
  rw [show period=intake+11 by decide,run_add]
  exact g.admit.receive

theorem Turn.regenerate (g : Turn x (pair true r) m y) (s : Strike d k) :
    Admission (Twig.change x d k intake) (m (pair false r)) y := by
  have h := leg (g.home.edited s)
  have l : 15977+d≤Ivy.period := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [Twig.change,←Pine.afterEdit _ _ _ l] at h
  exact h

end Rule30.ForwardLoom.Bend.Wheel
