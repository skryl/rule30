import Rule30.TrackMeshMirror

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)

def loops (w : Word) := 2*(body w-4)

def Timer (B : Board) (a q : Nat) (w : Word) (n : Nat) :=
  ∃U V m x t,Replies B a q U V ∧ Meet U V m x ∧ Visit (stamp a q) m x t ∧
    TrackPointer.Repeat x (loops w) t (stamp n q)

variable {u : Word} (h : u≠[]) {a j n : Nat} {v w : Word}

theorem balance (a j x : Nat) (g : 2^(limit j v)=2*x) (l : w≠[]) :
    stamp (a+2^(limit j v)*body w) (depth j)=
      stamp a (depth j)+16*x+x*(2*loops w) := by
  have e : 4≤body w := by
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil l
    rw [Queue.body];omega
  have z : 4*body w=16+2*loops w := by unfold loops;omega
  unfold stamp
  rw [g,Nat.mul_add,Nat.mul_comm (2*x) (body w)]
  have b : 2*(body w*(2*x))=16*x+x*(2*loops w) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_right_comm 2 (body w) 2,
      show (2:Nat)*2=4 by decide,z,Nat.add_mul,Nat.mul_comm (2*loops w) x]
  rw [b];omega

include h in
theorem exactTimer (z : epoch u+a=launch j v) (g : 0<j) (l : w≠[]) :
    Timer (place u) a (depth j) w n ↔ n=a+2^(limit j v)*body w := by
  obtain ⟨U,p,y,f⟩ := lag h z
  obtain ⟨x,_,e⟩ := even j g v
  let V := U+2*2^(limit j v)
  have b : V=U+4*x := by unfold V;omega
  have m := catchUp b
  have r := slowReturn (A:=stamp a (depth j)) (m:=V+x) (x:=x) (by omega)
  have k := balance a j x e l
  constructor
  · rintro ⟨U',V',m',x',t,i,o,s,w⟩
    obtain ⟨rfl,rfl⟩ := (f U' V').mp i
    obtain ⟨rfl,rfl⟩ := o.unique m
    have := s.unique r
    have := w.exact
    unfold stamp at *;omega
  rintro rfl
  refine ⟨U,V,_,x,_,(f U V).mpr ⟨rfl,rfl⟩,m,r,?_⟩
  rw [k]
  exact TrackPointer.roundTrips _ _ _

end Rule30.TrackMesh
