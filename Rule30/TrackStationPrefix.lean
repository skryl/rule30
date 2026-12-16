import Rule30.TrackStationHistory

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

variable {B C : Board} {s f a d m n t : Nat} {b : Bool} {w : Word}

theorem Choose.order (v : Choose B s f a b d m) : s<a ∧ a≤d := by
  obtain ⟨i,⟨_,_,_,_,g⟩,_⟩ := v
  refine ⟨i.1,?_⟩
  split at g
  · omega
  have := g.1
  omega

theorem Choose.replace (v : Choose B s f a b d m) (h : History B C d) :
    Choose C s f a b d m := by
  have r := v.order.2
  obtain ⟨i,⟨u,g,l,j,x⟩,y⟩ := v
  have z {k : Nat} := h.pass (d:=f) (t:=k)
  refine ⟨i.replace (fun _ e => z (Nat.le_trans e r)),
    ⟨u,First.replace g (fun _ _ => h.latch r),(h.pass r).mp l,j.trans (h.read r l),?_⟩,
    (h.ending (Nat.le_refl _)).mp y⟩
  split at x <;> rename_i a'
  · rw [if_pos a'];exact x
  rw [if_neg a']
  exact First.replace x (fun _ e => h.pass e)

theorem Delay.transfer (v : Delay B w a n) (h : History B C n) :
    a<n ∧ Delay C w a n := by
  obtain ⟨r,s,t,x,k,f,g,j,u,p⟩ := v
  have := f.1
  have := g.1
  have := j.1.1
  have := p.exact
  have : t≤k := by obtain ⟨_,_,_,_⟩ := u;omega
  exact ⟨by omega,r,s,t,x,k,f.replace (fun _ e => h.fresh (by omega)),
    g.replace (fun _ e => h.fresh (by omega)),j,u,p⟩

theorem Finish.transfer (v : Finish B w a n b) (h : History B C n) :
    a≤n ∧ Finish C w a n b := by
  unfold Finish at *
  split at v <;> rename_i x
  · rw [if_pos x]
    have e : a≤n := by omega
    exact ⟨e,v.1,v.2.trans (h.fresh e)⟩
  rw [if_neg x]
  obtain ⟨r,y⟩ := v.1.transfer h
  exact ⟨by omega,y,v.2⟩

end Rule30.TrackStation
