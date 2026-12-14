import Rule30.CompassBeamFront

/-!
Measure the span at the moment of alignment in ordinary coordinates.
Only the simultaneous separation of two genuine edges is used.
The measurement does not reveal the previous survivor prefix.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Beam
open HeadPilot (q live seed)
open Center (Edge)

def Width (x : Row) (w : Nat) : Prop :=
  ∃ l r, Edge x l ∧ Front x r ∧ r-l=(w:Int)+8

theorem edge (s : Nat) : Edge (live s) (-2*↑(32*s+1:Nat)) := by
  have u := HeadPilot.leftmost.after (32*s+1)
  constructor
  · rw [live,Ruler.frame,show -2*(↑(32*s+1:Nat):Int)+↑(32*s+1:Nat)=0-↑(32*s+1:Nat) by omega]
    exact u.1
  intro i hi
  rw [live,Ruler.frame]
  exact u.2 _ (by omega)

theorem width (s t : Nat) :
    Width (run (live s) t) (64*s+2*t) :=
  ⟨_,_,(edge s).after t,moves (present s) t,by omega⟩

theorem atStrobe (s a : Nat) :
    Width (run (live s) (32*a)) (64*(s+a)) := by
  rw [show 64*(s+a)=64*s+2*(32*a) by omega]
  exact width s _

theorem only {x : Row} {w v : Nat} (a : Width x w) (b : Width x v) : w=v := by
  obtain ⟨l,r,p,h,u⟩ := a
  obtain ⟨i,j,g,f,z⟩ := b
  have e := Rightmost.unique h f
  by_cases m : l<i
  · have := g.2 _ m;rw [p.1] at this;contradiction
  by_cases m : i<l
  · have := p.2 _ m;rw [g.1] at this;contradiction
  omega

def Watch (x : Row) (a : Nat) (r : Int) (t : Nat) :=
  a≤t ∧ trigger (run x t) r=true ∧ ∀ u, a≤u → u<t → trigger (run x u) r=false

theorem watch {x : Row} {r : Int} (h : Front x r) {a t : Nat} (g : a≤t) :
    Watch x a (r+t) t :=
  ⟨g,(first h t).1,fun u _ b => (first h t).2 u b⟩

theorem watchUnique {x : Row} {r : Int} {t u a : Nat}
    (p : Watch x a r t) (g : Watch x a r u) : t=u := by
  by_cases v : t<u
  · have := g.2.2 t p.1 v;rw [p.2.1] at this;contradiction
  by_cases v : u<t
  · have := p.2.2 u g.1 v;rw [g.2.1] at this;contradiction
  omega

end Rule30.Rotor.Front.Pair.Compass.Beam
