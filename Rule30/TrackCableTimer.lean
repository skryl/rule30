import Rule30.TrackCablePulse

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)
open TrackPointer (Meet Visit Repeat trips)

def Timer (start k : Nat) (p : Wire) (L : Line) (a : Nat) (w : Word) (n : Nat) :=
  ∃r s t x m,First (Arrival p L) a r ∧ First (Arrival p L) (r+1) s ∧
    Meet (atSite start k r) (atSite start k s) t x ∧
    Visit (atSite start k a) t x m ∧ Repeat x (trips w) m (atSite start k n)

variable {start k : Nat} {p : Wire} {L : Line} {a n m : Nat} {w : Word}

theorem Timer.unique (g : Timer start k p L a w n) (h : Timer start k p L a w m) :
    n=m := by
  obtain ⟨r,s,t,x,z,v,f,j,l,e⟩ := g
  obtain ⟨r',s',t',x',k',v',f',j',l',e'⟩ := h
  have := v.unique v';subst r'
  have := f.unique f';subst s'
  obtain ⟨rfl,rfl⟩ := j.unique j'
  have := l.unique l';subst k'
  have y := e.exact.trans e'.exact.symm
  unfold atSite at y;omega

variable {u : Word} (h : u≠[]) {v : Word} {j : Nat}

include h in
theorem delay (g : Regular L u j a) (z : epoch u+a=launch j v) (l : w≠[]) :
    Timer start k (code u) L a w (a+2^(limit j v)*body w) := by
  let R := 2^(limit j v)
  let r := R-epoch u
  have b := (full j v).2
  rw [←z] at b
  have e : epoch u+r=R := Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) b)
  obtain ⟨x,y⟩ := pair h g z e
  have d := TrackPointer.junction (r:=atSite start k r) (s:=atSite start k (r+R))
    (by have := Nat.two_pow_pos (limit j v);unfold atSite R;omega)
  rw [show atSite start k (r+R)-atSite start k r=2*R by unfold atSite;omega] at d
  refine ⟨r,r+R,_,_,_,x,y,d,TrackPointer.visit (by unfold atSite;omega),?_⟩
  have f : atSite start k (a+R*body w)=
      atSite start k a+4*(2*R)+2*R*(2*trips w) := by
    unfold atSite
    rw [TrackPointer.schedule w l,Nat.mul_add R,Nat.mul_add 2 a,
      Nat.mul_add 2 (R*4),Nat.mul_assoc 2 R (2*trips w)]
    omega
  change Repeat _ _ _ (atSite start k (a+R*body w))
  rw [f]
  exact TrackPointer.roundTrips _ _ _

end Rule30.TrackCable
