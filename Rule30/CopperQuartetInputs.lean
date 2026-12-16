import Rule30.CopperQuartetSetup

/-! Two independent dyadic displacements have two distinct known physical boundaries. All four finite installations are different. -/
namespace Rule30.Copper.Quartet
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
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

/-- A dyadic change to the tape's bijective-binary value has a known
    easternmost physical difference, even after the common dilation. -/
theorem change (q : Socket) (d : Nat) (o : d%2=1) (u v : Word)
    (j : Nat) (l : j≤q.command) (e : age 0 v=age 0 u+2^j) :
    Rightmost (mounted q d v) (mounted q d u) (q.clock.tap j-Chant.base q) := by
  have t (w : Word) (i : Int) (h : q.clock.tap j-Chant.base q≤i) :
      mounted q d w i=q.clock.row (q.bias+shift q d+d*age 0 w) (Chant.base q+i) := by
    have r : q.ray<q.clock.tap j := q.clock.decreasing (Nat.lt_succ_of_le l)
    rw [mounted,Chant.board,place,Chant.rail _ _ _ (by omega),Socket.original,entry _ _ o]
  constructor
  · rw [t _ _ (Int.le_refl _),t _ _ (Int.le_refl _),
      show Chant.base q+(q.clock.tap j-Chant.base q)=q.clock.tap j by omega,e,
      Nat.mul_add,←Nat.add_assoc,Nat.mul_comm d (2^j),q.clock.stride,decide_eq_true o]
    simp
  intro i h
  rw [t _ _ (by omega),t _ _ (by omega),e,Nat.mul_add,←Nat.add_assoc,Nat.mul_comm d (2^j)]
  exact q.clock.periodic _ _ _ _ (by omega)

variable (h n z : Nat)
def column (j : Nat) :=
  let q := rig h n z
  q.clock.tap j-Chant.base q

theorem xInput (y : Bool) :
    Rightmost (row h n z true y) (row h n z false y) (column h n z (r h)) := by
  have g : r h<s h := (grid h n).lt
  have b : s h≤K h n := (grid h n).room
  exact change (rig h n z) _ (odd h n) _ _ _ (show r h≤K h n by omega) (xCost h n y)

theorem yInput (x : Bool) :
    Rightmost (row h n z x true) (row h n z x false) (column h n z (s h)) :=
  change (rig h n z) _ (odd h n) _ _ _ (grid h n).room (yCost h n x)

theorem separate : column h n z (s h)<column h n z (r h) := by
  have a : (rig h n z).clock.tap (s h)<(rig h n z).clock.tap (r h) :=
    (rig h n z).clock.decreasing (grid h n).lt
  dsimp only [column]
  omega

theorem injective (x y u v : Bool) (e : row h n z x y=row h n z u v) :
    x=u ∧ y=v := by
  have a (i j : Bool) : row h n z i j (column h n z (r h))=
      row h n z i false (column h n z (r h)) := by
    cases j
    · rfl
    exact (yInput h n z i).2 _ (separate h n z)
  have b := (a x y).symm.trans ((congrFun e _).trans (a u v))
  have c : x=u := by
    have l := (xInput h n z false).1
    cases x <;> cases u
    · rfl
    · exact False.elim (l b.symm)
    · exact False.elim (l b)
    rfl
  subst u
  refine ⟨rfl,?_⟩
  have l := (yInput h n z x).1
  cases y <;> cases v
  · rfl
  · exact False.elim (l (congrFun e.symm _))
  · exact False.elim (l (congrFun e _))
  rfl

end Rule30.Copper.Quartet
