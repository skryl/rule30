import Rule30.CompassBellCrestTempoFieldCarryLiltDecision

/-! A uniform stationary-cell trace law for all streams of pairs.
The next operand cannot reach this sensor during the current turn. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Routing.Op (Pins LeftEq)
open Fir (view)

variable {m q : Menu} {i j k t : Nat} {x y z u : Row} {a b : Bool}

theorem sameBorder (x y : Row) (a b : Bool) :
    Pins (Choral.cover a x) 16549 (Choral.cover b y) := by
  intro j l r
  by_cases e : a=b
  · subst b
    exact Choral.preserve (b:=a) (k:=0) (x:=x) (y:=y)
      (by intro _ _ _;omega) _ (by omega) r
  exact (Choral.different e x y).2 _ (by omega)

theorem pins (h : Choral.Loaded m i x) (g : Choral.Loaded q j y) : Pins x 16549 y := by
  intro r l u
  rw [h.covered _ u,g.covered _ u]
  exact sameBorder _ _ _ _ _ l u

theorem any (m q : Menu) (i j : Nat) :
    Pins (Choral.ground m i) 16549 (Choral.ground q j) :=
  pins (m:=m) (i:=i) (q:=q) (j:=j) (fun _ _ => rfl) (fun _ _ => rfl)

theorem early (h : Choral.Loaded m i x) (g : Choral.Loaded q j y) (l : t<7830) :
    run x t Oak.station=run y t Oak.station := by
  apply light_cone
  intro r a b
  exact pins h g _ (by unfold Oak.station at a;omega) (by unfold Oak.station at b;omega)

theorem common (h : Recur.Guard x (Oak.drive.make z) a)
    (g : Recur.Guard y (Oak.drive.make u) b) (p : Pins z 16549 u) (l : t≤140037) :
    run x t (-23)≠run y t (-23) ↔ Ash.pulse t ∧ a≠b := by
  let v : Row := fun i => if i<0 then Oak.drive.make z i else y i
  have d : Recur.Guard v (Oak.drive.make z) b := ⟨fun _ r => if_pos r,g.2.1,g.2.2⟩
  have f := Oak.drive.preserve p
  rw [Oak.duration.2] at f
  have e : run y t (-23)=run v t (-23) := by
    apply light_cone
    intro i s _
    rw [show v i=if i<0 then Oak.drive.make z i else y i by rfl]
    split
    · rename_i r
      rw [g.1 i r,f i (by omega) r]
    rfl
  rw [e]
  exact h.common d l

theorem late (h : Choral.Loaded m i x) (g : Choral.Loaded q j y)
    (l : 9184≤t) (r : t<period) :
    run x t Oak.station≠run y t Oak.station ↔ Recur.gap t ∧
      Recur.result (x 0) (m i)≠Recur.result (y 0) (q j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  have f := common h.transmit g.transmit (any _ _ _ _) (t:=n)
    (by unfold period at r;omega)
  rw [Recur.out,Recur.out,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
    show Ash.pulse n ↔ Recur.gap (9184+n) by unfold Ash.pulse Recur.gap;omega] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
