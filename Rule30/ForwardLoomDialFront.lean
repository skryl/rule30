import Rule30.ForwardLoomDialStation

/-! A dyadic lag in the initial strobe age. Every
higher physical ray is unchanged at every ordinary tick. The
rightmost discrepancy is always the selected Queue head ray. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Balance (Station)
open Lens (panel dyadic)

variable (n : Nat) (e : Nat) {h : Nat}

def ref := ForwardLoom.Lens.stretch (panel n) (selected n) 0

theorem visible (z : Int) (l : (station n).ray≤z) :
    start n e z=(ref n).row e (z+(station n).shift) := by
  rw [start,(station n).initial _ _ l,ref,ForwardLoom.Lens.row]
  rfl

theorem place (l : h≤address n+1) :
    (clock n e).tap h=(ref n).tap h-(station n).shift := by
  rw [ref,ForwardLoom.Lens.tap]
  exact ForwardLoom.Lens.notch (station n) (dyadic n) (selected n) e h l

theorem within (l : h≤address n+1) :
    (station n).ray≤(clock n e).tap h := by
  have v : (clock n e).tap (address n+1)=(station n).ray :=
    ForwardLoom.Lens.selected (station n) (dyadic n) (selected n) e
  rw [←v]
  rcases Nat.lt_or_eq_of_le l with z|z
  · exact Int.le_of_lt ((clock n e).decreasing z)
  rw [z];omega

theorem front (l : h≤address n+1) :
    Rightmost (start n (e+lag n h)) (start n e) ((clock n e).tap h) := by
  have g : Rightmost ((ref n).row (e+lag n h)) ((ref n).row e) ((ref n).tap h) := by
    obtain ⟨r,p,u⟩ := resolve n l
    rw [p]
    refine ⟨?_,(ref n).periodic _ _ _⟩
    rw [Clock.stride,u]
    simp
  have b := within n e l
  have p := place n e l
  constructor
  · rw [visible n _ _ b,visible n _ _ b,p,Int.sub_add_cancel]
    exact g.1
  intro z d
  rw [visible n _ _ (by omega),visible n _ _ (by omega)]
  exact g.2 _ (by omega)

theorem allTimes (l : h≤address n+1) (t : Nat) :
    Rightmost (Ruler.frame (start n (e+lag n h)) t) (Ruler.frame (start n e) t) ((clock n e).tap h) :=
  Ruler.front (front n e l) _

theorem safe {i j : Nat} (l : i≤index n) (d : j<i) (t : Nat) :
    let x := Ruler.frame (start n (e+lag n (defects i))) t
    let y := Ruler.frame (start n e) t
    Glass.read x (Glass.slot (clock n e) j)=Glass.read y (Glass.slot (clock n e) j) := by
  have a : defects i≤address n+1 := by unfold defects address;omega
  have b := allTimes n e a t
  apply Glass.alike
  intro z u _
  apply b.2
  change Glass.slot (clock n e) i<z
  have := Glass.below (clock n e) d
  omega

end Rule30.SparseTag.Ratio.Dial
