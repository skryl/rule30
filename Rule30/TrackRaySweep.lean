import Rule30.TrackRayView

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

def Ray (x : Row) (p : Int) (n : Nat) :=
  First (fun i => view x p i=false) 0 n

variable {x : Row} {p : Int} {n : Nat}

theorem miss (f : Clear x p n) (l : 0<n)
    (a : x (p-n)≠TrackBeacon.pair (p-n-p)) : view x p n=false := by
  match n with
  | 0 => omega
  | 1 =>
    simp only [view,point,show (1:Nat)/2=0 by decide,run,Int.natCast_zero,
      Int.natCast_one,Int.add_zero]
    rw [Int.natCast_one,show TrackBeacon.pair (p-1-p)=true from decide_eq_true (by omega)] at a
    exact Bool.eq_false_iff.mpr a
  | k+2 =>
    rw [show TrackBeacon.pair (p-↑(k+2:Nat)-p)=false from decide_eq_false (by omega)] at a
    rw [invert (f.initial _ (by omega)) f.zeros,show x (p-↑(k+2:Nat))=true by cases g : x (p-↑(k+2:Nat)) <;> simp_all]
    rfl

theorem path (h : Rightmost x (fun i => TrackBeacon.pair (i-p)) (p-n)) (l : 0<n) :
    Ray x p n := by
  have c : Clear x p n := fun i u _ => h.2 _ u
  exact ⟨Nat.zero_le _,miss c l h.1,fun k _ e f => Bool.noConfusion ((c.initial k e).symm.trans f)⟩

/-- At a common tick distinct launches have disjoint two-site windows. -/
theorem separate (p : Int) (a b t : Nat) (l : a<b) (e : b≤t) :
    point (p+a) (2*(t-a)) < point (p+b) (2*(t-b)+1) := by
  rw [(pair ..).1,(pair ..).2];omega

/-- No later state is spliced into a scan. -/
theorem sample (x : Row) (a : Nat) (p : Int) (d : Nat) :
    view (run x a) p d=run x (a+d/2) (point p d) := by
  rw [view,run_add]

end Rule30.TrackRay
