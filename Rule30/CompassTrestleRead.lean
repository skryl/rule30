import Rule30.CompassTrestlePilot

/-!
A colour of one means a positive symbol. Colour two starts a second
search whose result distinguishes a negative symbol from empty. This is
the same operation on both pairs, on both initial and late openings.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open ForwardBounce (Desk)
open ForwardLocal (probe Fast ride)

inductive Read (d : Nat) : Desk → Bank → Option Bool → Desk → Bank → Prop
  | one {a v b w} : Step d a v b w 1 → Read d a v (some true) b w
  | zero {a v b w c z} : Step d a v b w 2 → Step d b w c z 1 → Read d a v (some false) c z
  | empty {a v b w c z} : Step d a v b w 2 → Step d b w c z 4 → Read d a v none c z

variable {O d : Nat} {a b : Desk} {v w : Bank} {Ready : Desk → Prop} {bit : Option Bool}

theorem Armed.read (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : Read d a v bit b w) :
    ForwardBounce.Read (probe d) a bit b ∧ Armed O d Ready b w := by
  cases f with
  | one f =>
    obtain ⟨u,g⟩ := r.advance s f
    exact ⟨.one u,g⟩
  | zero f q =>
    obtain ⟨u,g⟩ := r.advance s f
    obtain ⟨z,k⟩ := g.advance s q
    exact ⟨.zero u z,k⟩
  | empty f q =>
    obtain ⟨u,g⟩ := r.advance s f
    obtain ⟨z,k⟩ := g.advance s q
    exact ⟨.empty u z,k⟩

theorem Armed.loadRead (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : ForwardBounce.Read (probe d) a bit b) :
    ∃ w, Read d a v bit b w ∧ Armed O d Ready b w := by
  cases f with
  | one f =>
    obtain ⟨_,u,g⟩ := r.lift s f
    exact ⟨_,.one u,g⟩
  | zero f q =>
    obtain ⟨_,u,g⟩ := r.lift s f
    obtain ⟨_,z,k⟩ := g.lift s q
    exact ⟨_,.zero u z,k⟩
  | empty f q =>
    obtain ⟨_,u,g⟩ := r.lift s f
    obtain ⟨_,z,k⟩ := g.lift s q
    exact ⟨_,.empty u z,k⟩

inductive Survey (d : Nat) : Desk → Bank → Desk → Bank → Prop
  | last {a v b w} : Read d a v none b w → Survey d a v b w
  | step {a v b w c z h} :
      Read d a v (some h) b w → Survey d b w c z → Survey d a v c z

theorem Armed.survey (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : Survey d a v b w) :
    ForwardBounce.Survey (probe d) a b ∧ Armed O d Ready b w := by
  induction f with
  | last f =>
    obtain ⟨u,g⟩ := r.read s f
    exact ⟨.last u,g⟩
  | step f _ ih =>
    obtain ⟨u,g⟩ := r.read s f
    obtain ⟨z,k⟩ := ih g
    exact ⟨.step u z,k⟩

theorem Armed.loadSurvey (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : ForwardBounce.Survey (probe d) a b) :
    ∃ w, Survey d a v b w ∧ Armed O d Ready b w := by
  induction f generalizing v with
  | last f =>
    obtain ⟨_,u,g⟩ := r.loadRead s f
    exact ⟨_,.last u,g⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := r.loadRead s f
    obtain ⟨_,z,k⟩ := ih g
    exact ⟨_,.step u z,k⟩

end Rule30.Rotor.Front.Pair.Compass.Trestle
