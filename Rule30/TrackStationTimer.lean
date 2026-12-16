import Rule30.TrackStationHit

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackPointer (Meet Visit Repeat trips)

def Delay (B : Board) (w : Word) (a n : Nat) :=
  ∃r s t x k,First (Fresh B) a r ∧ First (Fresh B) (r+1) s ∧
    Meet r s t x ∧ Visit a t x k ∧ Repeat x (trips w) k n

variable {B : Board} {w : Word} {a n m : Nat}

theorem Delay.unique (g : Delay B w a n) (h : Delay B w a m) : n=m := by
  obtain ⟨r,s,t,x,k,v,z,j,l,e⟩ := g
  obtain ⟨r',s',t',x',k',v',z',j',l',e'⟩ := h
  have := v.unique v';subst r'
  have := z.unique z';subst s'
  obtain ⟨rfl,rfl⟩ := j.unique j'
  have := l.unique l';subst k'
  exact e.exact.trans e'.exact.symm

variable {u : Word} (h : u≠[]) {j : Nat} {v : Word}

include h in
theorem arrive (e : epoch u+a=launch j v) (g : w≠[]) :
    Delay (place u) w a (a+2^(limit j v)*body w) := by
  have z := full j v
  rw [←e] at z
  let r := 2^(limit j v)-epoch u
  have f : epoch u+r=2^(limit j v) :=
    Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) z.2)
  have p := Nat.two_pow_pos (limit j v)
  have l : a≤r := by omega
  have y := TrackPointer.timing h w g z.1 z.2 f (.inr l) (by omega)
  obtain ⟨i,s,t,x,k,b,_,c,_,o,q,m⟩ := y
  have d : Fresh (place u)=Record (reading u) :=
    funext fun _ => propext (fresh h)
  rw [Delay,d]
  exact ⟨i,s,t,x,k,b,c,o,q,m⟩

end Rule30.TrackStation
