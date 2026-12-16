import Rule30.TrackChimeCourier

/-! Padding by ten ordinary turns fixes both port labels.
Choosing 391 pads moves a single raw bit one cell to the west
in 35 triplet blocks, preserving both block boundaries and phase. -/
namespace Rule30.TrackChime.Courier
open TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open Fir (view)
set_option Elab.async false
set_option maxHeartbeats 1200000

def ten := List.replicate 10 (command 24)
def stay : Nat → Row → Row
  | 0,y => y
  | n+1,y => Sequence.lay ten (stay n y)

def period (n : Nat) := 64360+187560*n
def load (n : Nat) (y : Row) := supplyRow (stay n y)
def move (n : Nat) (x : Row) := view (run x (period n)) (-1)

variable {x y : Row} {b : Bool} {n : Nat}

theorem slow : period 391=35*2097152 := rfl
theorem size : Sequence.size ten=187560 := rfl
theorem fixed (b : Bool) : Sequence.eval ten (label b)=label b := by decide +revert +kernel

theorem hold (g : Ready x (stay n y) (label b)) :
    Ready (run x (187560*n)) y (label b) := by
  induction n generalizing x with
  | zero => exact g
  | succ n ih =>
    rw [stay] at g
    have v := Sequence.send g
    rw [size,fixed] at v
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact ih v

theorem agree (n : Nat) {j : Int} (l : j<0)
    (h : ∀k : Int,j+187560*↑n≤k → k<0 → x k=y k) : stay n x j=stay n y j := by
  induction n generalizing j with
  | zero => exact h _ (by omega) l
  | succ n ih =>
    rw [stay,stay]
    apply Sequence.same _ l
    intro t r a
    rw [size] at r
    exact ih a (fun k s b => h _ (by omega) b)

theorem cut (n : Nat) {j : Int} (l : j<0)
    (h : ∀k : Int,j+↑(period n+1)≤k → k<0 → x k=y k) : load n x j=load n y j := by
  apply same l
  intro t r a
  exact agree n a (fun k s b => h _ (by unfold period;omega) b)

theorem deliver (g : Port x (load n y) b) : Port (move n x) y b := by
  have h := hold (n:=n) (y:=y) (core g)
  rw [Fir.view_run,←run_add] at h
  exact collect h

def prepare (n : Nat) : Nat → Row → Row
  | 0,y => y
  | k+1,y => load n (prepare n k y)

def trip (n : Nat) (x : Row) (k : Nat) := view (run x (period n*k)) (-↑k)

theorem next (n : Nat) (x : Row) (k : Nat) : trip n x (k+1)=move n (trip n x k) := by
  funext j
  rw [trip,Nat.mul_succ,move,trip,Fir.view_run,←run_add,view,view,view]
  congr 1;omega

theorem ship {k : Nat} (g : Port x (prepare n k y) b) :
    Port (trip n x k) y b := by
  induction k generalizing x with
  | zero =>
    rw [show trip n x 0=x by funext j;rw [trip,view];simp [run]]
    exact g
  | succ k ih =>
    have e : trip n x (k+1)=trip n (move n x) k := by
      funext j
      rw [trip,Nat.mul_succ,Nat.add_comm,trip,move,Fir.view_run,←run_add,view,view,view]
      congr 1;omega
    rw [e]
    exact ih (deliver g)

end Rule30.TrackChime.Courier
