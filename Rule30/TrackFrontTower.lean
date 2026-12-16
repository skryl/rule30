import Rule30.TrackFrontPeriodColumns
import Rule30.TrackHeartbeatEdge

namespace Rule30.TrackFront.Tower
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low)
open TrackHeartbeat (Beat Settles)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 420000

/-! Any two distinct settling columns force a common eventual
period everywhere to their west. For a quiet Wicket the whole
background already supplies the first clock. -/

def Closed (x : Row) (i : Int) (p : Nat) :=
  0<p ∧ ∃T,∀j,j≤i → Beat x j p T

def Quiet (x : Row) (a : Int) := Ready x a ∧ ∀k,¬Low x a k

variable {x : Row} {a i j : Int} {p q s t : Nat}

theorem join (d : i<j) (h : Settles x i) (g : Settles x j) :
    ∃p,Closed x j p := by
  obtain ⟨p,T,hp,u⟩ := h
  obtain ⟨q,U,hq,v⟩ := g
  have b : Beat x i (p*q) (max T U) := fun k e => u.times q k (by omega)
  have c : Beat x j (p*q) (max T U) := by
    rw [Nat.mul_comm]
    exact fun k e => v.times p k (by omega)
  obtain ⟨n,m,l,_,sync⟩ := TrackHeartbeat.loop d (Nat.mul_pos hp hq) b c
  refine ⟨m-n,by omega,n,?_⟩
  intro r e t f
  have y := sync r e (t-n)
  rw [show n+(t-n)=t by omega,show m+(t-n)=t+(m-n) by omega] at y
  exact y.symm

theorem western (h : Quiet x a) (d : j<a) : Beat x j 11 0 := by
  intro u _
  rw [Coupler.Wicket.quiet h.1 h.2 _ d,Coupler.Wicket.quiet h.1 h.2 _ d]
  apply same
  omega

theorem settled (h : Quiet x a) (g : Settles x j) : ∃p,Closed x j p := by
  have l : min a j-1<j := by omega
  exact join l ⟨11,0,by decide,western h (by omega)⟩ g

theorem past (h : Quiet x a) (g : Settles x j) (d : i≤j) : Settles x i := by
  obtain ⟨p,u,T,v⟩ := settled h g
  exact ⟨p,T,u,v i d⟩

end Rule30.TrackFront.Tower
