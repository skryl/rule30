import Rule30.ForwardRhythmLoad

/-!
One adjacent pair waits at the source during setup. The other
reads through the stop contact and becomes the rear marker.
Three walkers start at +8, +8 and −8 during the header. The
fourth stays at zero to receive the first handoff.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget data launch code)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk start coast scale level)
open ForwardEdge (At Port)
open ForwardLocal (now total rate inject Steps Home steps)

def Prime (d : Nat) (a : Desk) (t : Nat) (z : Port) (i j : Int) :=
  ∃ k x y, Steps 8 0 (budget d 1) i ∧ Steps 8 0 (budget d 1) k ∧ Steps (-8) 0 (budget d 1) x ∧
    Load d a k x z j y ∧ Home 4 (now d z.pose) y (now d (coast d a t))

variable {d t u : Nat} {a : Desk} {z v : Port} {i j m r : Int}

theorem Prime.unique (h : Prime d a t z i j) (g : Prime d a u v m r) :
    t=u ∧ z=v ∧ i=m ∧ j=r := by
  obtain ⟨_,_,_,p,r,q,k,s⟩ := h
  obtain ⟨_,_,_,p',r',q',k',s'⟩ := g
  obtain rfl := p.exact.trans p'.exact.symm
  obtain rfl := r.exact.trans r'.exact.symm
  obtain rfl := q.exact.trans q'.exact.symm
  obtain ⟨rfl,rfl,rfl⟩ := k.unique k'
  have z := s.unique s'
  simp only [coast,now] at z
  exact ⟨inject d (by omega),rfl,rfl,rfl⟩

theorem prime (p : Program) (w : Word) :
    let d := (data p).length
    let a := start d ((code p).row w)
    let O := launch 0 w
    ∃ t z i j, Prime d a t z i j ∧ Active p O true 0 w (coast d a t) i ∧
      At p O z (level 0 w+2) (92*scale 0 w) ∧ j=size d (scale 0 w) ∧
      now d z.pose<now d (coast d a t) := by
  let d := (data p).length
  let a := start d ((code p).row w)
  let O := launch 0 w
  have h : Active p O false 0 w a (width d 0) :=
    ⟨initial p w,by simp [point,base,ForwardBounce.stage_first,a,start,O],rfl⟩
  obtain ⟨z,y,k,l,b⟩ := h.scan (-8*budget d 1)
  let t := 128*scale 0 w+1
  have e : O+t=point true 0 w := by
    rw [point,base,if_pos rfl,ForwardBounce.stage_first]
    unfold O t
    omega
  have c : now d (coast d a t)=128*budget d (scale 0 w)+budget d 1 := by
    simp only [coast,now,a,start,t,ForwardDuet.times,rate d 128,Nat.add_zero]
  have f : now d a=budget d 1 := by simp [now,a,start]
  have s := total d z.pose O
  rw [l.date,rate] at s
  have g := l.early
  rw [Nat.pow_add,show 2^2=4 from rfl,Nat.mul_comm _ 4,rate] at g
  change z.pose.lag<4*budget d (scale 0 w) at g
  have i : now d z.pose<now d (coast d a t) := by omega
  have m := point_level false 0 w
  have n := point_level true 0 w
  rw [←h.date] at m
  rw [←e] at n
  have u := h.ready.move m (show a.time≤t by change 1≤_;unfold t;omega) n (Nat.le_refl _)
  refine ⟨t,z,_,_,⟨_,_,_,?_,?_,?_,k,returnTo (by decide) (Nat.le_of_lt i) ?_⟩,⟨u,e,rfl⟩,l,rfl,i⟩
  · simpa [width,unit] using steps 8 0 (budget d 1)
  · simpa [width,unit] using steps 8 0 (budget d 1)
  · simpa using steps (-8) 0 (budget d 1)
  change y+size d (scale 0 w)= -8*budget d 1+4*((now d z.pose:Int)-now d a)+8*budget d 1 at b
  rw [size,f] at b
  change y+4*((now d (coast d a t):Int)-now d z.pose)=0
  omega

end Rule30.ForwardRhythm
