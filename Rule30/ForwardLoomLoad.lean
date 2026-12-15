import Rule30.ForwardLoomWindow

/-!
Initialization uses the original unpadded Queue launch. Each input
activation remembers only the bit of the previous one. The extra
zero in the Wave scan is thereby omitted.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

open ForwardWave (turns)

variable {p : Program} {w u v : Word} {n : Nat} {c d e : Post p w}
  {g : Option Bool} {x y z : Burst}

abbrev unitLine : Nat → Unit := fun _ => ()

abbrev Hand (c d : Post p w) (g : Option Bool) :=
  c.Send d g unitLine unitLine

theorem hand (c : Post p w) : ∃ d, Hand c d c.command := by
  obtain ⟨d,y,h⟩ := c.transmit unitLine
  rw [Subsingleton.elim y unitLine] at h
  exact ⟨d,h⟩

/-- At a station add the preceding bit (if present) to the rear
of each burst that passes after activation. The activation itself
carries this station's freshly decoded symbol to its successor. -/
inductive Load : Post p w → Option Bool → Burst → Post p w → Burst → Prop
  | done {c g x} : c.command=none → Load c g x c x
  | more {c d e g b x y} : Hand c d (some b) →
      Load d (some b) (emit g.toList x) e y → Load c g x e y

def Boot (d : Post p w) (y : Burst) :=
  ∃ c, c.time 0=1 ∧ Load c none (train [] 0) d y

theorem Load.unique (a : Load c g x d y) (b : Load c g x e z) :
    d=e ∧ y=z := by
  induction a with
  | done a =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | more b => cases a.symm.trans b.choice
  | more a _ ih =>
    cases b with
    | done b => cases b.symm.trans a.choice
    | more b h =>
      obtain ⟨rfl,u,_⟩ := a.unique b
      rw [←u] at h
      exact ih h

theorem Boot.unique (a : Boot d y) (b : Boot e z) : d=e ∧ y=z := by
  obtain ⟨c,h,m⟩ := a
  obtain ⟨f,u,l⟩ := b
  obtain rfl := c.same (h.trans u.symm)
  exact m.unique l

theorem load (h : c.Open n v) (g : Option Bool) (u : Word) :
    ∃ d y, Load c g (train u 0) d y ∧
      d.End (n+v.length) ∧ y=train (u++g.toList++v) 0 := by
  induction v generalizing c n g u with
  | nil =>
    obtain ⟨d,a⟩ := hand c
    rw [h.extra] at a
    have r := h.drain a
    refine ⟨d,_,.more a (.done r.done),r,?_⟩
    rw [append,List.append_nil]
  | cons b v ih =>
    obtain ⟨d,a⟩ := hand c
    rw [h.bit] at a
    obtain ⟨e,y,t,s,m⟩ := ih (h.pop a) (some b) (u++g.toList)
    rw [←append] at t
    refine ⟨e,y,.more a t,?_,?_⟩
    · rw [List.length_cons,show n+(v.length+1)=n+1+v.length by omega]
      exact s
    simp [m]

theorem boot (p : Program) (w : Word) :
    ∃ d : Post p w, ∃ y, Boot d y ∧ d.End w.length ∧ y=train w 0 := by
  obtain ⟨c,u,h⟩ := Post.firstPost p w
  obtain ⟨d,y,t,s,m⟩ := load h none []
  exact ⟨d,y,⟨c,u,t⟩,by simpa using s,by simpa using m⟩

theorem Boot.endPoint (a : Boot d y) : d.End w.length ∧ y=train w 0 := by
  obtain ⟨e,z,h,r⟩ := boot p w
  obtain ⟨rfl,rfl⟩ := a.unique h
  exact r

/-- Every outgoing startup burst in a load has one extra delay gate
at most. A later pulse on this segment can only arrive after it drains. -/
def Fits (c : Post p w) (x : Burst) :=
  ∀ i, (c.rank+1)*unit p<i → quiet x i

inductive Out : Post p w → Option Bool → Burst → Post p w → Burst → Prop
  | first {c d b g x} : Hand c d (some b) → Out c g x c (emit g.toList x)
  | later {c d e b g x y} : Hand c d (some b) →
      Out d (some b) (emit g.toList x) e y → Out c g x e y

theorem Out.fits (h : Out c g x d y) (z : x=train u 0) (b : u.length≤c.rank) :
    Fits d y := by
  induction h generalizing u with
  | @first c d b' g x h =>
    rw [z,append]
    have l := Nat.le_mul_of_pos_right (c.rank+1) (positive p)
    intro i d
    apply over _ (by omega)
    cases g <;> simp <;> omega
  | @later c d e b' g x y h _ ih =>
    refine ih (by rw [z,append]) ?_
    have := h.link.deeper
    cases g <;> simp <;> omega

end Rule30.ForwardLoom
