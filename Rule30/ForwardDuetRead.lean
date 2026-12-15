import Rule30.ForwardDuetMotor

/-!
One or two driven passes give a symbol. The initial rear pair
runs the same procedure until the empty decision. Each subsequent
pass begins with the very same adjacent sites, with only the
four-state motion control reset.
-/
namespace Rule30.ForwardDuet
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel data code budget)
open CTS (Program)
open Pulse (Word)
open ForwardDelay (view)
open ForwardTandem (Film Cursor Aligned Link Hop Read)

def Visit (d : Nat) (x z : Row) (h : Nat) := Ride d none x x z x h

inductive Observe (d : Nat) (x : Row) : Option Bool → Row → Prop
  | one {y} : Visit d x y 1 → Observe d x (some true) y
  | zero {y z} : Visit d x y 2 → Visit d y z 1 → Observe d x (some false) z
  | empty {y z} : Visit d x y 2 → Visit d y z 4 → Observe d x none z

inductive Prepare (d : Nat) : Row → Row → Prop
  | last {x y} : Observe d x none y → Prepare d x y
  | step {x y z b} : Observe d x (some b) y → Prepare d y z → Prepare d x z

def Ready (p : Program) (L : Film) (a : Cursor) (x : Row) :=
  Seat L a x ∧ ∃ s, Aligned p L a s

def entry (d : Nat) (x : Row) := view x (budget d 1) (-2)

variable {p : Program} {L : Film} {a b c : Cursor} {x y z : Row} {d t u k l : Nat}
variable {w : Word} {f g : Option Bool}

theorem Visit.unique (p : Visit d x y k) (q : Visit d x z l) : y=z ∧ k=l :=
  ⟨(Ride.unique p q).1,(Ride.unique p q).2.2⟩

theorem Observe.unique (p : Observe d x f y) (q : Observe d x g z) : f=g ∧ y=z := by
  cases p with
  | one h =>
    cases q with
    | one k => exact ⟨rfl,(h.unique k).1⟩
    | zero k _ | empty k _ => have := (h.unique k).2;contradiction
  | zero h i =>
    cases q with
    | one k => have := (h.unique k).2;contradiction
    | zero k l =>
      obtain rfl := (h.unique k).1
      exact ⟨rfl,(i.unique l).1⟩
    | empty k l =>
      obtain rfl := (h.unique k).1
      have := (i.unique l).2
      contradiction
  | empty h i =>
    cases q with
    | one k => have := (h.unique k).2;contradiction
    | zero k l =>
      obtain rfl := (h.unique k).1
      have := (i.unique l).2
      contradiction
    | empty k l =>
      obtain rfl := (h.unique k).1
      exact ⟨rfl,(i.unique l).1⟩

theorem Prepare.unique (f : Prepare d x y) (g : Prepare d x z) : y=z := by
  induction f generalizing z with
  | last h =>
    cases g with
    | last k => exact (h.unique k).2
    | step k _ => have := (h.unique k).1;contradiction
  | step h _ ih =>
    cases g with
    | last k => have := (h.unique k).1;contradiction
    | step k l =>
      obtain rfl := (h.unique k).2
      exact ih l

theorem Ready.pass (h : Ready p L a x) (y : Row) (f : Link L g a t b u k) :
    ∃ z, Ride (data p).length g x y z (frame y (budget (data p).length (u-t))) k ∧
      Ready p L b z := by
  obtain ⟨j,s,w⟩ := h
  obtain ⟨z,r,q⟩ := transported w j y f
  obtain ⟨i,m,e⟩ := Ruler.decompose s w.positive
  obtain ⟨_,v,l⟩ := w.link e g t
  obtain rfl := (f.unique v).1
  exact ⟨z,r,q,_,l⟩

theorem Ready.hop (h : Ready p L a x) (f : Hop L a b k) :
    ∃ z, Visit (data p).length x z k ∧ Ready p L b z := by
  obtain ⟨z,r,l⟩ := h.pass x f
  simp only [Nat.sub_self,budget,Nat.mul_zero,Ruler.origin] at r
  exact ⟨z,r,l⟩

theorem Ready.see (h : Ready p L a x) (q : Read L a f b) :
    ∃ z, Observe (data p).length x f z ∧ Ready p L b z := by
  cases q with
  | one i =>
    obtain ⟨_,f,g⟩ := h.hop i
    exact ⟨_,.one f,g⟩
  | zero i j =>
    obtain ⟨_,f,g⟩ := h.hop i
    obtain ⟨_,u,v⟩ := g.hop j
    exact ⟨_,.zero f u,v⟩
  | empty i j =>
    obtain ⟨_,f,g⟩ := h.hop i
    obtain ⟨_,u,v⟩ := g.hop j
    exact ⟨_,.empty f u,v⟩

theorem Ready.prime (h : Ready p L a x) (q : ForwardTandem.Prepare L a b) :
    ∃ z, Prepare (data p).length x z ∧ Ready p L b z := by
  induction q generalizing x with
  | last i =>
    obtain ⟨_,f,g⟩ := h.see i
    exact ⟨_,.last f,g⟩
  | step i _ ih =>
    obtain ⟨_,f,g⟩ := h.see i
    obtain ⟨_,u,v⟩ := ih g
    exact ⟨_,.step f u,v⟩

theorem opened (p : Program) (w : Word) :
    let L := Queue.Echo.rows (data p).length ((code p).row w)
    let x := entry (data p).length ((code p).row w)
    ∃ a b z, ForwardTandem.Docked p L a b 0 w ∧
      Ready p L a x ∧ Prepare (data p).length x z ∧ Ready p L b z := by
  obtain ⟨a,b,i,h⟩ := ForwardTandem.begin p w
  have r : Ready p (Queue.Echo.rows (data p).length ((code p).row w)) a
      (entry (data p).length ((code p).row w)) := by
    refine ⟨⟨0,h.front.high.1,?_⟩,_,h.front⟩
    rw [i.1]
    funext k
    simp [entry,Queue.Echo.rows,view,ForwardPulse.rail,Ruler.origin]
  obtain ⟨z,f,g⟩ := r.prime i.2.2
  exact ⟨a,b,z,h,r,f,g⟩

end Rule30.ForwardDuet
