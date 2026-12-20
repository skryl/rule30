import Rule30.GridRevisitClockRailVerticalFront

/-! The local vertical test detects every legitimate front. Move the
single stationary column west by 163 sites so even a launch at distance
zero supplies enough clock history. -/
namespace Rule30.Grid.Revisit.ClockRail.Vertical
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 40000
set_option maxRecDepth 40000

variable {s n d i k t r q : Nat} {y : Row} {b : Bool}
variable {e a : Nat} {z : Row}

theorem first (h : Clear z e) (l : 163≤e+a)
    (g : ∃j≤ -(↑a:Int),Rule30.run z t j≠Rule30.run blank t (j-↑e)) :
    ∃u,e+a<u ∧ u≤t ∧ alarm z (-↑a) u ∧
      (∀v<u,Rule30.run z v (-↑a)=Rule30.run blank v (-↑a-↑e)) ∧
      ∀v<u,¬alarm z (-↑a) v := by
  let bad := fun v : Nat => Rule30.run z v (-↑a)!=Rule30.run blank v (-↑a-↑e)
  let u := Odometer.first bad t
  obtain ⟨b,r,w⟩ := Odometer.first_spec bad t
  have p (v : Nat) (m : v<u) : Rule30.run z v (-↑a)=Rule30.run blank v (-↑a-↑e) := by
    simpa [bad,Odometer.blank] using r _ m
  have m : Rule30.run z u (-↑a)≠Rule30.run blank u (-↑a-↑e) := by
    intro f
    have q : u=t := w (by change bad u=false;simp [bad,f])
    have c (v : Nat) (m : v≤t) : Rule30.run z v (-↑a)=Rule30.run blank v (-↑a-↑e) := by
      by_cases y : v=u
      · rwa [y]
      exact p v (by omega)
    obtain ⟨j,rj,pj⟩ := g
    exact pj (wall h c _ rj)
  have d : e+a<u := Nat.lt_of_not_le (fun o => m (prior h _ (by omega)))
  have z' := deviation (y:=z) (t:=u) (offset (-↑a-↑e)) (-↑a) (by omega)
    (fun v m => by rw [p v m,column]) (by rwa [column] at m)
  exact ⟨u,d,b,z'.1,p,z'.2⟩

theorem received (h : Launch y s n d i b) (e' : e+n=s+d) (l : 163≤e+a) :
    ∃u,e+a<u ∧ u≤date i b (Wide.count (s+a) n d i b) ∧ alarm y (-↑a) (d+u) := by
  have p := Wide.placement (s+a) n d i b (by omega)
  have c := disturbed (e:=e) (a:=a) (k:=Wide.count (s+a) n d i b)
    (q:=Wide.port (s+a) n d i b) h e' (by omega)
  obtain ⟨u,w,g,f,_⟩ := first (clear h e') l ⟨_,by omega,c⟩
  exact ⟨u,w,g,shift _ _ f⟩

theorem launch (h : Launch y s n d i b) (l : n≤s+d) :
    ∃t,alarm y (-163) t := by
  obtain ⟨u,_,_,r⟩ := received (e:=s+d-n) (a:=163) h (by omega) (by omega)
  exact ⟨_,r⟩

theorem origin (h : Launch y s n d i b) (l : n+163≤s+d) :
    ∃t,alarm y 0 t := by
  obtain ⟨u,_,_,r⟩ := received (e:=s+d-n) (a:=0) h (by omega) (by omega)
  exact ⟨_,r⟩

end Rule30.Grid.Revisit.ClockRail.Vertical
