import Rule30.ForwardLoomRoute

/-!
The original Queue pulses supply the 01 passages and one fresh collision
per command. One sampled Boolean decides the corresponding appender
forever. Three auxiliary timing and data wires and the activation marker
are not part of Rule 30. No external position test enters the alarm.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

open Relay (Active)
open ForwardWeave (date)
open Queue (code)

def carried (p : Program) (w : Word) (t : Nat) (a : Int) (r : Relay p w) :=
  ∃ n s i, Active n r ∧ Crossing r s i ∧ date p s i=t ∧ ForwardWeave.site p s i=a

def armed (p : Program) (w : Word) (m : Mode p) (t : Nat) (a : Int) :=
  ∃ r, carried p w t a r ∧ r.tag m

def fires (p : Program) (w : Word) (m : Mode p) :=
  ∃ t a, armed p w m t a ∧ run ((code p).row w) t a=false

theorem unique {p : Program} {w : Word} {t : Nat} {a : Int} {r v : Relay p w}
    (g : carried p w t a r) (h : carried p w t a v) : r=v := by
  obtain ⟨n,s,i,e,c,rfl,rfl⟩ := g
  obtain ⟨k,b,j,z,y,l,m⟩ := h
  unfold ForwardWeave.site at m
  have d : i=j := by omega
  subst j
  rw [date,date] at l
  have u := Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (positive p) (room p))
    (Nat.add_right_cancel l)
  have q := c.first
  have x := y.first
  by_cases f : n<k
  · have := (e.later z f).1;omega
  by_cases f : k<n
  · have := (z.later e f).1;omega
  obtain rfl := (show n=k by omega)
  exact e.unique z

/-- On an activation, the zero selects the next collision, uniquely.
Off the activation no label is present. -/
theorem destination {p : Program} {w : Word} {t : Nat} {a : Int} {r v : Relay p w}
    (g : carried p w t a r) (h : r.Pass v) :
    run ((code p).row w) t a=false ↔
      t=date p (v.post.time 0) (station p v.post.rank) ∧
      a=ForwardWeave.site p (v.post.time 0) (station p v.post.rank) := by
  obtain ⟨n,s,i,e,c,rfl,rfl⟩ := g
  change ForwardWeave.cell p w s i=false ↔ _
  rw [c.ends h]
  have y := c.first.trans h.carrier.contact
  constructor
  · rintro rfl;rw [y];exact ⟨rfl,rfl⟩
  rintro ⟨d,z⟩
  unfold ForwardWeave.site at z
  omega

/-- The first contact of the two auxiliary timing pulses ends all further
production. The retained binary choices cannot regenerate a second alert
on the way past the now stationary rear. -/
theorem Relay.Active.exhausted {p : Program} {w : Word} {r v : Relay p w} {n k : Nat}
    (g : Active n r) (h : Active k v) (l : n≤k) (a : r.tag none) :
    ∃ u : Word, v.x=train u k ∧ u.length=n := by
  induction h with
  | first z =>
    obtain rfl := (show n=0 by omega)
    obtain rfl := g.unique (.first z)
    obtain ⟨u,b⟩ := g.reads
    exact ⟨u,b.data,(b.touched.mp a).symm⟩
  | @next d v j b f ih =>
    by_cases y : n=j+1
    · subst n
      obtain rfl := g.unique (.next b f)
      obtain ⟨u,t⟩ := g.reads
      exact ⟨u,t.data,(t.touched.mp a).symm⟩
    obtain ⟨u,e,z⟩ := ih (by omega)
    have x := d.sampled
    rw [e,select,List.getElem?_eq_none (by omega : u.length≤j)] at x
    have q : d.production=[] := by simp [Relay.production,←x]
    exact ⟨u,by rw [f.timing,Relay.output,q,emit,e,rotate],z⟩

theorem Relay.Active.single {p : Program} {w : Word} {r v : Relay p w} {n k : Nat}
    (g : Active n r) (h : Active k v) (a : r.tag none) (b : v.tag none) : r=v := by
  by_cases l : n≤k
  · obtain ⟨u,e,z⟩ := g.exhausted h l a
    rw [Relay.tag,e,contact] at b
    obtain rfl := (show n=k by omega)
    exact g.unique h
  obtain ⟨u,e,z⟩ := h.exhausted g (by omega) b
  rw [Relay.tag,e,contact] at a
  omega

/-- In empty-tape mode there is at most one positive spacetime sample,
including all subsequent arrivals on the same growing installation. -/
theorem once {p : Program} {w : Word} {t s : Nat} {a b : Int}
    (h : armed p w none t a) (u : run ((code p).row w) t a=false)
    (g : armed p w none s b) (z : run ((code p).row w) s b=false) :
    t=s ∧ a=b := by
  obtain ⟨r,m,e⟩ := h
  obtain ⟨v,l,y⟩ := g
  have h := m.choose_spec.choose_spec.choose_spec.1
  have g := l.choose_spec.choose_spec.choose_spec.1
  obtain rfl := h.single g e y
  obtain ⟨d,c⟩ := h.reads.choose_spec.sends
  obtain ⟨t',a'⟩ := (destination m c).mp u
  obtain ⟨s',b'⟩ := (destination l c).mp z
  exact ⟨t'.trans s'.symm,a'.trans b'.symm⟩

theorem correct (p : Program) (w : Word) (m : Mode p) :
    Halts CTS.next (target m) (CTS.initial p w) ↔ fires p w m := by
  constructor
  · rintro ⟨n,u⟩
    obtain ⟨r,e⟩ := Relay.active p w n
    obtain ⟨k,v,f,b⟩ := e.fires u
    obtain ⟨z,a⟩ := f.reads.choose_spec.sends
    exact ⟨_,_,⟨v,⟨k,_,_,f,a.zero.1,rfl,rfl⟩,b⟩,a.zero.2⟩
  rintro ⟨_,_,⟨_,⟨k,_,_,f,_,_,_⟩,b⟩,_⟩
  exact ⟨k,f.reads.choose_spec.sound b⟩

theorem empty (p : Program) (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial p w) ↔ fires p w none :=
  correct p w none

theorem marked (p : Plan.Target) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ fires p.prog w (some p.mark) :=
  correct p.prog w (some p.mark)

end Rule30.ForwardLoom
