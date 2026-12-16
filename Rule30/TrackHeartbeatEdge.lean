import Rule30.TrackHeartbeatSix

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! On an installation with a leftmost black cell, one eventual
periodic station already excludes every other station. No period,
word or onset has to be supplied uniformly across inputs. -/

def Settles (x : Row) (i : Int) := ∃p T,0<p ∧ Beat x i p T

variable {x : Row} {a b z : Int}

theorem exclusive (d : Center.Edge x z) (l : a<b)
    (h : Settles x a) (g : Settles x b) : False := by
  obtain ⟨p,T,hp,u⟩ := h
  obtain ⟨q,U,hq,v⟩ := g
  have au : Beat x a (p*q) (max T U) := fun k e => u.times q k (by omega)
  have bv : Beat x b (p*q) (max T U) := by
    rw [Nat.mul_comm]
    exact fun k e => v.times p k (by omega)
  obtain ⟨s,t,lt,_,sync⟩ := loop l (Nat.mul_pos hp hq) au bv
  let m := (z-b).toNat
  have y := sync (z-↑(t+m)) (by unfold m;omega) m
  rw [(d.after (s+m)).2 _ (by omega),(d.after (t+m)).1] at y
  contradiction

theorem Settles.absolute {A : Nat} (h : Settles (frame x A) a) :
    Settles x (a+↑A) := by
  obtain ⟨p,T,hp,u⟩ := h
  refine ⟨p,A+T,hp,?_⟩
  simpa [site,Ruler.origin] using transfer (A:=0) (T:=A+T) u (by omega)

theorem align {A B : Nat} (d : Center.Edge x z)
    (h : Settles (frame x A) a) (g : Settles (frame x B) b) :
    a+↑A=b+↑B := by
  have u : ¬ a+↑A<b+↑B := fun e => exclusive d e h.absolute g.absolute
  have v : ¬ b+↑B<a+↑A := fun e => exclusive d e g.absolute h.absolute
  omega

theorem only {A B : Nat} (d : Center.Edge x z)
    (h : Settles (frame x A) a) (g : Settles (frame x B) a) : A=B := by
  have := align d h g
  omega

end Rule30.TrackHeartbeat
