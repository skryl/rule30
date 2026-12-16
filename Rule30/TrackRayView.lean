import Rule30.TrackRayGate

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

/-- At elapsed time d the two successive indices 2d and 2d+1
are exactly the east and west bits of the same west-moving pair. -/
def point (p : Int) (n : Nat) := p-↑n+↑(n/2)
def view (x : Row) (p : Int) (n : Nat) := run x (n/2) (point p n)

theorem pair (p : Int) (d : Nat) :
    point p (2*d)=p-d ∧ point p (2*d+1)=p-d-1 := by
  unfold point;omega

variable {x : Row} {p : Int} {n : Nat}

/-- The right input is the previous sample. The left input is
the original scanned bit, arriving from the west through zeros. -/
theorem invert (h : view x p n=true)
    (g : ∀i,p-↑(n+2:Nat)<i → i≤p-2 → x i=false) :
    view x p (n+2)= !x (p-↑(n+2:Nat)) := by
  have a := east (t:=n/2) (p:=p-↑(n+2:Nat)) (x:=x)
    (fun i u l => g i u (by omega))
  unfold view at *
  rw [show (n+2)/2=n/2+1 by omega,run,step,
    show point p (n+2)-1=p-↑(n+2:Nat)+↑(n/2) by unfold point;omega,
    show point p (n+2)+1=point p n by unfold point;omega,
    a,h,localRule,Bool.or_true,Bool.xor_true]

def Clear (x : Row) (p : Int) (n : Nat) :=
  ∀i,p-↑n<i → i≤p → x i=TrackBeacon.pair (i-p)

theorem Clear.zeros (f : Clear x p n) (i : Int) (u : p-↑n<i) (l : i≤p-2) : x i=false :=
  (f _ u (by omega)).trans (decide_eq_false (by omega))

theorem Clear.initial (f : Clear x p n) (k : Nat) (l : k<n) : view x p k=true := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [view,point,show (0:Nat)/2=0 by decide,run,Int.natCast_zero,Int.sub_zero,Int.add_zero]
      rw [f p (by omega) (by omega),Int.sub_self];rfl
    | 1 =>
      simp only [view,point,show (1:Nat)/2=0 by decide,run,Int.natCast_zero,Int.natCast_one,Int.add_zero]
      rw [f _ (by omega) (by omega)]
      exact decide_eq_true (by omega)
    | k+2 =>
      rw [invert (ih k (by omega) (by omega))
        (fun i u z => f.zeros i (by omega) z),f.zeros _ (by omega) (by omega)]
      rfl

end Rule30.TrackRay
