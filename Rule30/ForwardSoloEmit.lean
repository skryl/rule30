import Rule30.ForwardSoloWrite

/-!
The pair is relaunched only on a successful return. In the
absence of a write the same probe continues directly. Its west
ticks contribute eight units each to the walker's position.
-/
namespace Rule30.ForwardSolo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open ForwardTandem (Film)
open ForwardBounce (Desk Search Read Follows point)
open ForwardLocal (Steps steps)

structure Lane where
  head : Desk
  credit : Int
  late : Bool

def source (L : Film) (t : Nat) (late : Bool) : Lane := ⟨reset L t,0,late⟩

def Ready (R : Desk → Prop) (x : Lane) :=
  R x.head ∧ x.credit=8*x.head.lag

inductive Emit (L : Film) (d : Nat) (H : Search) : Word → Lane → Lane → Prop
  | done {x} : Emit L d H [] x x
  | put {b w x t y} : Write d H x.late b x.head x.credit t →
      Emit L d H w (source L t true) y → Emit L d H (b::w) x y

def Pop (H : Search) (x : Lane) (b : Bool) (y : Lane) :=
  Read H x.head (some b) y.head ∧ Steps 8 x.credit (y.head.lag-x.head.lag) y.credit ∧
    y.late=x.late

variable {L : Film} {O d n : Nat} {H : Search} {R : Desk → Prop} {x y z : Lane}
  {w r : Word} {a b : Bool}

theorem Pop.unique (f : Follows O d H R) (g : Pop H x a y) (h : Pop H x b z) :
    a=b ∧ y=z := by
  obtain ⟨j,k⟩ := g.1.unique f h.1
  have u := g.2.1.exact
  rw [k] at u
  refine ⟨Option.some.inj j,?_⟩
  have m := u.trans h.2.1.exact.symm
  have q := g.2.2.trans h.2.2.symm
  cases y
  cases z
  exact (Lane.mk.injEq ..).mpr ⟨k,m,q⟩

theorem Emit.unique (f : Follows O d H R) (g : Emit L d H w x y) (h : Emit L d H w x z) :
    y=z := by
  induction g generalizing z with
  | done => cases h;rfl
  | put i _ ih =>
    cases h with
    | put j m =>
      obtain rfl := i.unique f j
      exact ih m

theorem System.pop (s : System L O d H R) (g : Ready R x)
    (h : O+x.head.time=point x.late n (b::w)) :
    ∃ y, Pop H x b y ∧ Ready R y ∧ O+y.head.time=point y.late (n+1) w := by
  obtain ⟨a,i,j,m⟩ := s.follows.pop g.1 h
  refine ⟨⟨a,x.credit+8*↑(a.lag-x.head.lag),x.late⟩,⟨i,steps _ _ _,rfl⟩,⟨j,?_⟩,m⟩
  have u := (elapsed (s.back.read g.1 i).1).1
  have e := g.2
  change x.credit+8*↑(a.lag-x.head.lag)=8*(a.lag:Int)
  omega

theorem System.emit (s : System L O d H R) (g : Ready R x)
    (h : O+x.head.time=point x.late n w) (r : Word) :
    ∃ y, Emit L d H r x y ∧ Ready R y ∧ O+y.head.time=point y.late n (w++r) := by
  induction r generalizing w x with
  | nil =>
    rw [List.append_nil]
    exact ⟨x,.done,g,h⟩
  | cons b r ih =>
    obtain ⟨t,i,e,j⟩ := s.write g.1 h b
    rw [←g.2] at i
    have k : Ready R (source L t true) := ⟨j,by simp [source,reset]⟩
    obtain ⟨y,l,a,m⟩ := ih (w:=w++[b]) k e
    rw [List.append_assoc] at m
    exact ⟨y,.put i l,a,m⟩

end Rule30.ForwardSolo
