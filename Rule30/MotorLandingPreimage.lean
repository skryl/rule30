import Rule30.MotorLandingDetect
import Rule30.QuickLibrarySteerBack
import Rule30.RotatingDriver

/-!
Prepare one common left half from a reference row. Only the two rays
immediately above the target communicate with it. The preparation
depends on their expected trace and duration. It is done once for
both data values and every compatible exterior on the right.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing
open Ruler (frame same)
open Signal (heard matchAt delay plateQuiet)

def head (r : Int) (t : Nat) := r+↑(t+1:Nat)-36

def goal (c : Row) (r : Int) (t : Nat) : Row := fun i =>
  if i<head r t then wall (head r t) i else
  if i≤r+↑(t+1:Nat) then (mark false).testBit (i-head r t).toNat else run c (t+1) i

def prelude (c : Row) (r : Int) (t : Nat) :=
  Back.repair c (t+1) (r+↑(t+1:Nat)) (goal c r t)

def Low (x c : Row) (r : Int) (t : Nat) := ∀ i≤r, x i=prelude c r t i

def Room (r : Int) (t : Nat) := 43*↑(t+1:Nat)+11<head r t

variable {x c : Row} {r : Int} {t : Nat}

private theorem beyond (c : Row) (r : Int) (t : Nat) :
    ∀ i>r+↑(t+1:Nat), goal c r t i=run c (t+1) i := by
  intro i hi
  rw [goal,if_neg (by unfold head;omega),if_neg (by omega)]

theorem prepared (c : Row) (r : Int) (t : Nat) :
    run (prelude c r t) (t+1)=goal c r t :=
  (Back.restore (beyond c r t)).1

theorem reference (c : Row) (r : Int) (t u : Nat) (i : Int) (hi : r<i) :
    frame (prelude c r t) u i=frame c u i := by
  apply same (a:=r+1) _ u i (by omega)
  intro k hk
  exact (Back.restore (beyond c r t)).2 0 (by omega) k (by omega)

theorem zero (c : Row) (r : Int) (t : Nat) :
    frame (prelude c r t) (t+1) r=false := by
  rw [frame,prepared,goal,if_neg (by unfold head;omega),if_pos (by omega),
    show (r+↑(t+1:Nat)-head r t).toNat=36 by unfold head;omega]
  decide

theorem lower (h : Low x c r t) (i : Int) (lt : i<head r t-42*↑(t+1:Nat)) :
    x i=wall (head r t-25*↑(t+1:Nat)) i := by
  have w : ∀ k<head r t, goal c r t k=wall (head r t) k :=
    fun k hk => if_pos hk
  rw [h i (by unfold head at lt;omega)]
  exact Back.lower (beyond c r t) w _ lt

theorem quiet (h : Low x c r t) (room : Room r t) {u : Nat} (lt : u<t+1) :
    ¬ matchAt x u := by
  have q (k : Nat) (le : k≤u+11) :
      run x k 0=run (wall (head r t-25*↑(t+1:Nat))) k 0 := by
    apply light_cone
    exact fun i _ bound => lower h i (by unfold Room at room;omega)
  rintro ⟨a,b,d⟩
  exact plateQuiet _ u ⟨(q _ (by omega)).symm.trans a,(q _ (by omega)).symm.trans b,
    (q _ (by omega)).symm.trans d⟩

theorem after (h : Low x c r t) (room : Room r t) :
    heard x ↔ heard (run x (t+1)) := by
  constructor
  · rintro ⟨u,p⟩
    have le : t+1≤u := Nat.le_of_not_gt fun e => quiet h room e p
    refine ⟨u-(t+1),(delay _ _).mp ?_⟩
    rw [Nat.add_sub_of_le le]
    exact p
  rintro ⟨u,p⟩
  exact ⟨t+1+u,(delay _ _).mpr p⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Landing
