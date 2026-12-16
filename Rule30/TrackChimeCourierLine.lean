import Rule30.TrackChimeCourierDelay
import Rule30.HiddenTileHollySixteenPeriod

/-! One ultimately periodic western supply works for both bits and
an unbounded number of westward hops. The bit occupies site 4 initially.
No eastern continuation is required. -/
namespace Rule30.TrackChime.Courier
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (place placed repeating limit)
open Routing.Op (LeftEq)
open Fir (view)
set_option Elab.async false
set_option maxHeartbeats 1200000

def control (n : Nat) : Row := fun j =>
  if j<0 then prepare n ((-j).toNat/(period n+1)+1) (fun _ => false) j else false

def initial (west : Row) (b : Bool) (east : Row) : Row := fun j =>
  if j<0 then west j else if j<5 then (word b).testBit j.toNat else east (j-5)

variable {x y : Row} {b : Bool} {n : Nat}

theorem startup (west : Row) (b : Bool) (east : Row) : Port (initial west b east) west b := by
  constructor
  · intro j l
    rw [initial,if_pos l]
  intro k l
  rw [initial,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem only (west east : Row) (j : Int) :
    initial west false east j≠initial west true east j ↔ j=4 := by
  rw [initial,initial]
  split
  · simp_all;omega
  split
  · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  simp_all;omega

theorem stable (n a b : Nat) (j : Int) (l : j<0)
    (u : -j≤↑((period n+1)*a:Nat)) (v : -j≤↑((period n+1)*b:Nat)) :
    prepare n a x j=prepare n b y j := by
  induction a generalizing b j with
  | zero => simp at u;omega
  | succ a ih =>
    cases b with
    | zero => simp at v;omega
    | succ b =>
      rw [prepare,prepare]
      rw [Nat.mul_succ] at u v
      apply cut n l
      intro k r s
      exact ih _ _ s (by omega) (by omega)

theorem installed (n : Nat) : LeftEq (control n) (load n (control n)) := by
  have bound (i : Nat) : i≤(period n+1)*(i/(period n+1)+1) := by
    rw [Nat.mul_succ]
    have a := Nat.div_add_mod i (period n+1)
    have b := Nat.mod_lt i (show 0<period n+1 by omega)
    omega
  intro j l
  rw [control,if_pos l,prepare]
  apply cut n l
  intro k a b
  rw [control,if_pos b]
  apply stable _ _ _ _ b
  · have q := bound (-j).toNat
    rw [Nat.mul_succ] at q
    omega
  have := bound (-k).toNat
  omega
theorem travel (g : Port x (control n) b) (k : Nat) : Port (trip n x k) (control n) b := by
  induction k with
  | zero =>
    rw [show trip n x 0=x by funext j;rw [trip,view];simp [run]]
    exact g
  | succ k ih =>
    rw [next]
    exact deliver ⟨ih.1.trans (installed n),ih.2⟩

theorem cell (g : Port x (control n) b) (k : Nat) :
    run x (period n*k) (4-↑k)=b := by
  have a := (window (travel g k)).2.2.2.2
  rw [trip,view,show -(k:Int)+4=4-↑k by omega] at a
  exact a

theorem exterior (n : Nat) :
    ∃a p,0<p ∧ a+p≤limit (period n) (period n+1) ∧ Birch.Exterior (control n) a p := by
  have g := collect (b:=false) (placed (control n) (label false))
  apply repeating (i:=label false) (by omega) (by unfold period;omega)
  rw [show (↑(period n):Int)-↑(period n+1:Nat)= -1 by omega]
  have h := (travel g 1).1
  rw [trip,Nat.mul_one] at h
  exact h

end Rule30.TrackChime.Courier
