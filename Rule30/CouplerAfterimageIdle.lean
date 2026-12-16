import Rule30.CouplerAfterimageSearch

/-! Any finite startup timer before a late wake can be copied.
The test after waking remains unrestricted. This statement
assumes the test must succeed for arbitrarily late wakes. -/
namespace Rule30.Coupler.Afterimage
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open Ruler (frame)
open Queue.Flare.Mill (slide slideRun)
open Current (boot offset setup encode origin)
open Chorus (Wake wakeSite)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Track.Twin.Fixed (P)
open TrackBeacon.Residue (Stops)
variable {b m : Nat}

def idle (step : Fin b → Fin b) (a : Fin b) : Nat → Fin b
  | 0 => a
  | n+1 => step (idle step a n)

def Late (step : Fin b → Fin b) (a : Fin b) (test : Fin b → Test) (m : Nat) (w : Word) :=
  let x := (encode P).row w
  ∀L : Nat,∃s t,edge P w≤s ∧ L≤t ∧ Wake x s t ∧
    test (idle step a t) (s%↑m) (t%m) (slide (run x t) s)

theorem eventual (step : Fin b → Fin b) (a : Fin b) :
    ∃T r,0<r ∧ ∀x y,T≤x → T≤y → x%r=y%r → idle step a x=idle step a y := by
  have q : TrackBeacon.Residue.Repeats (fun n => (idle step a n).val) := by
    apply TrackBeacon.Residue.eventual _ b (fun n => Fin.isLt _)
    intro x y h
    dsimp only
    rw [idle,idle,show idle step a x=idle step a y from Fin.ext h]
  obtain ⟨T,r,h,f⟩ := q
  exact ⟨T,r,h,fun x y p g e => Fin.ext (f x y p g e)⟩

theorem impossible (step : Fin b → Fin b) (a : Fin b) (test : Fin b → Test) (e : 0<m) :
    ¬∀x y,Late step a test m (tape x y) ↔ Stops ⟨0,x,y⟩ := by
  intro h
  obtain ⟨T,r,p,f⟩ := eventual step a
  obtain ⟨x,y,d,_,_,_,q,u,v,g⟩ := alternative (Nat.mul_pos e p) T
  have k := Nat.dvd_trans (Nat.dvd_mul_right m r) q
  have l := Nat.dvd_trans (Nat.dvd_mul_left r m) q
  apply u
  apply (h x x).mp
  intro N
  obtain ⟨s,t,b,c,w,z⟩ := (h y x).mpr v (N+T)
  refine ⟨s-39*↑d,d+t,?_,by omega,(translated g b).wake w,?_⟩
  · unfold edge offset at *
    rw [g] at b
    omega
  have shift (M : Nat) (r : M∣d) : (d+t)%M=t%M := by
    obtain ⟨k,q⟩ := r
    rw [q,Nat.mul_add_mod_self_left]
  rw [originShift g,phase k,shift _ k,f (d+t) t (by omega) (by omega) (shift _ l)]
  exact z

end Rule30.Coupler.Afterimage
