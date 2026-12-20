import Rule30.LampStopOctaveMeterGate

/-!
The last bit on the low rail is the actual sign comparison at a
fixed site. Its polarity changes the next speed immediately. If
edited, the altered value survives to the next command and retards
the endpoint by an explicitly bounded amount.
-/
namespace Rule30.LampStop.Octave.Meter.Gate
open HiddenFollow.Phase
open Wander (Cmd space time value)

def penalty (g : Nat) (z : Int) := 68*(length g-z.toNat)

theorem locate (d : Bool) (g : Nat) (z : Int) (l : z≤↑g) :
    ↑(space (front g z))-↑(time d (front g z))+3060*z=(↑(gap g):Int) ∧
    value d (front g z)=sign z := by
  by_cases h : z≤0
  · obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (ramp g) (field (-z).toNat)
    obtain ⟨p,q,y⟩ := ramp_cost d g
    obtain ⟨u,v,r⟩ := count_size true (-z).toNat
    rw [front,if_pos (by simp [sign,h]),high,a,t,b,p,q,y,u,v,r,gap,sign,decide_eq_true h]
    exact ⟨by omega,rfl⟩
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d clear (line (length g-z.toNat))
  obtain ⟨p,q,y⟩ := line_cost false (length g-z.toNat)
  rw [front,if_neg (by simp [sign,h]),low,a,t,b,show value d clear=false by rfl,
    show space clear=4983 by rfl,show time d clear=3742 by rfl,p,q,y,
    show duration false=9294 by rfl,gap,sign,decide_eq_false h,length]
  exact ⟨by omega,rfl⟩

theorem exchanged (d : Bool) (g : Nat) (z : Int) (h : - (↑g:Int)≤z) (l : z≤↑g) :
    time d (front g z)+time (!sign z) (finalPart g z)=ticks g+penalty g z ∧
    value (!sign z) (finalPart g z)=false := by
  by_cases e : z≤0
  · obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (ramp g) (field (-z).toNat)
    obtain ⟨_,q,y⟩ := ramp_cost d g
    obtain ⟨_,v,_⟩ := count_size true (-z).toNat
    obtain ⟨_,r,c⟩ := end_cost false g (g-(-z).toNat)
    rw [front,finalPart,if_pos (by simp [sign,e]),if_pos (by simp [sign,e]),high,t,
      q,y,v,sign,decide_eq_true e,Bool.not_true,r,c,show duration false=9294 by rfl,ticks,penalty]
    exact ⟨by omega,rfl⟩
  obtain ⟨_,_,_,t,_⟩ := Wander.algebra d clear (line (length g-z.toNat))
  obtain ⟨_,q,_⟩ := line_cost false (length g-z.toNat)
  obtain ⟨_,_,f,s,_⟩ := Wander.algebra true (line (z.toNat-1)++tip) (endRail g g)
  obtain ⟨_,_,w,k,_⟩ := Wander.algebra true (line (z.toNat-1)) tip
  obtain ⟨_,m,n⟩ := line_cost true (z.toNat-1)
  obtain ⟨_,r,c⟩ := end_cost false g g
  rw [front,finalPart,if_neg (by simp [sign,e]),if_neg (by simp [sign,e]),low,t,
    show value d clear=false by rfl,show time d clear=3742 by rfl,q,sign,
    decide_eq_false e,Bool.not_false,s,f,k,w,m,n,show time true tip=9226 by rfl,
    show value true tip=false by rfl,r,c,show duration false=9294 by rfl,
    show duration true=9226 by rfl,ticks,penalty,length]
  exact ⟨by omega,rfl⟩

theorem margin (g : Nat) (z : Int) (l : z≤↑g) : 6052*g+68≤penalty g z := by
  unfold penalty length
  omega

end Rule30.LampStop.Octave.Meter.Gate
