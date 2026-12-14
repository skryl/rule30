import Rule30.CompassRaceRelay

/-!
Finite test for a completed contest. It accepts only after the
first-contact bits of all competitors have actually appeared.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Ruler (frame)
open Queue (someUpTo anyBound)

def opensAt (f : Sensor) (x : Row) (i : Int) (t : Nat) :=
  f (run x t) i && (List.range t).all fun a => !f (run x a) i

def hitAt (x : Row) (s : Int) (d : Nat) :=
  (pair x s (d/2)==some d) && (List.range (d/2)).all fun a => pair x s a==none

def seen (f : Sensor) (x : Row) (i s : Int) (t d : Nat) :=
  (List.range t).any fun a =>
    decide (a+d/2<t) && opensAt f x i a && hitAt (frame x a) s d

def winsAt (f : Sensor) (x : Row) (r s : Int) (u : Nat) (cs : List Nat) (t b : Nat) :=
  decide (b∈cs) && someUpTo (2*t) fun d =>
    seen f x (r+↑(u*b:Nat)) s t d && cs.all fun n =>
      decide (n=b) || (List.range d).any fun z => seen f x (r+↑(u*n:Nat)) s t z

theorem firstTest (f : Sensor) (x : Row) (i : Int) (t : Nat) :
    opensAt f x i t=true ↔ Fires f x i t := by
  simp [opensAt,Fires]

theorem contactTest (x : Row) (s : Int) (d : Nat) :
    hitAt x s d=true ↔ Hit x s d := by
  simp [hitAt,Hit]

theorem seenTest {f : Sensor} {x : Row} {r : Int} (h : Exact f x r)
    (s : Int) (u n t d : Nat) :
    seen f x (r+↑(u*n:Nat)) s t d=true ↔ Leg x s u n d ∧ u*n+d/2<t := by
  simp only [seen,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,firstTest,contactTest]
  constructor
  · rintro ⟨a,_,⟨v,p⟩,g⟩
    rw [firesUnique p (h _)] at v g
    exact ⟨g,v⟩
  rintro ⟨p,g⟩
  exact ⟨u*n,by omega,⟨g,h _⟩,p⟩

theorem test {f : Sensor} {x : Row} {r : Int} (h : Exact f x r)
    (s : Int) (u : Nat) (cs : List Nat) (t b : Nat) :
    winsAt f x r s u cs t b=true ↔ Win x s u cs b ∧ Ready x s u cs t := by
  simp only [winsAt,Bool.and_eq_true,decide_eq_true_eq,anyBound,List.all_eq_true,
    Bool.or_eq_true,List.any_eq_true,List.mem_range,seenTest h]
  constructor
  · rintro ⟨p,d,_,⟨g,v⟩,k⟩
    constructor
    · refine ⟨p,_,g,?_⟩
      intro n a e
      obtain ⟨z,i,l,_⟩ := (k _ a).resolve_left e
      exact ⟨_,l,i⟩
    intro n a
    rcases k _ a with e|⟨z,_,l,w⟩
    · subst n;exact ⟨_,g,v⟩
    exact ⟨_,l,w⟩
  rintro ⟨⟨p,d,g,k⟩,w⟩
  obtain ⟨u',q,v⟩ := w _ p
  have := unique q g
  subst u'
  refine ⟨p,d,by omega,⟨g,v⟩,?_⟩
  intro n a
  by_cases e : n=b
  · exact .inl e
  obtain ⟨z,l,i⟩ := k _ a e
  obtain ⟨y,j,r'⟩ := w _ a
  rw [unique j l] at r'
  exact .inr ⟨z,i,l,r'⟩

end Rule30.Rotor.Front.Pair.Compass.Race
