import Rule30.CopperAnthemSetup

/-! The two repeated input blocks retain distinct easternmost physical boundaries. All four ordinary installations differ. -/
namespace Rule30.Copper.Anthem
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

theorem change (q : Socket) (d : Nat) (o : d%2=1) (u v : Word)
    (w : Nat) (odd : w%2=1) (j : Nat) (l : j≤q.command) (e : age 0 v=age 0 u+w*2^j) :
    Rightmost (Quartet.mounted q d v) (Quartet.mounted q d u) (q.clock.tap j-Chant.base q) := by
  have t (w : Word) (i : Int) (h : q.clock.tap j-Chant.base q≤i) :
      Quartet.mounted q d w i=q.clock.row (q.bias+shift q d+d*age 0 w) (Chant.base q+i) := by
    have r : q.ray<q.clock.tap j := q.clock.decreasing (Nat.lt_succ_of_le l)
    rw [Quartet.mounted,Chant.board,place,Chant.rail _ _ _ (by omega),Socket.original,entry _ _ o]
  constructor
  · rw [t _ _ (Int.le_refl _),t _ _ (Int.le_refl _),
      show Chant.base q+(q.clock.tap j-Chant.base q)=q.clock.tap j by omega,e,
      Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc d w,Nat.mul_comm (d*w) (2^j),q.clock.stride,decide_eq_true (oddProduct o odd)]
    simp
  intro i h
  rw [t _ _ (by omega),t _ _ (by omega),e,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc d w,Nat.mul_comm (d*w) (2^j)]
  exact q.clock.periodic _ _ _ _ (by omega)

variable (h n : Nat)
def column (j : Nat) :=
  let q := rig h n
  q.clock.tap j-Chant.base q

theorem xInput (y : Bool) :
    Rightmost (row h n true y) (row h n false y) (column h n 1) := by
  have g : 1<s h := (grid h n).lt
  have b : s h≤K h n := (grid h n).room
  exact change (rig h n) _ (odd h n) _ _ _ (factorOdd h) _ (show 1≤K h n by omega) (xCost h n y)

theorem yInput (x : Bool) :
    Rightmost (row h n x true) (row h n x false) (column h n (s h)) :=
  change (rig h n) _ (odd h n) _ _ _ (factorOdd h) _ (grid h n).room (yCost h n x)

theorem separate : column h n (s h)<column h n 1 := by
  have a : (rig h n).clock.tap (s h)<(rig h n).clock.tap 1 :=
    (rig h n).clock.decreasing (grid h n).lt
  dsimp only [column]
  omega

theorem injective (x y u v : Bool) (e : row h n x y=row h n u v) :
    x=u ∧ y=v := by
  have a (i j : Bool) : row h n i j (column h n 1)=
      row h n i false (column h n 1) := by
    cases j
    · rfl
    exact (yInput h n i).2 _ (separate h n)
  have b := (a x y).symm.trans ((congrFun e _).trans (a u v))
  have c : x=u := by
    have l := (xInput h n false).1
    cases x <;> cases u
    · rfl
    · exact False.elim (l b.symm)
    · exact False.elim (l b)
    rfl
  subst u
  refine ⟨rfl,?_⟩
  have l := (yInput h n x).1
  cases y <;> cases v
  · rfl
  · exact False.elim (l (congrFun e.symm _))
  · exact False.elim (l (congrFun e _))
  rfl

end Rule30.Copper.Anthem
